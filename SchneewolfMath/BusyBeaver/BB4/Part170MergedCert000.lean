import SchneewolfMath.BusyBeaver.BB4Partition

set_option Elab.async false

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

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c53M : Machine 4 := unpackMachine4 1422053217
noncomputable def c53tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3f1c0fc4c3f1f03c700f1303c403f1c00c4c0f0f03c000f0000c30030c03c000f1
noncomputable def c53tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c00f3000cc00f3c33830cecc33bf0ce0c03b003d0c00bf3f1ccfc4f3f1000f7300e
noncomputable def c53t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c53tl c53tr
noncomputable def c53S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c53t⟩
theorem c53tl_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tl.values = true := by
  decide +kernel
theorem c53tr_closed : every (GhostNGram.checkLocal c53M c53S 2) c53tr.values = true := by
  decide +kernel
theorem c53t_closed : every (GhostNGram.checkLocal c53M c53S 2) c53t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c53tl c53tr (by decide +kernel) c53tl_closed c53tr_closed
noncomputable def c53 : VerifiedNonhalting4 := ⟨c53M,
  GhostNGram.check_neverHalts c53M c53S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c53t_closed)⟩
noncomputable def c54M : Machine 4 := unpackMachine4 2702053217
noncomputable def c54tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3f10cfc703f1c03c403f130fc7c0f0c00c700f0000c000f0303c000f1
noncomputable def c54tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00ff003ff0cecc338f0ce3000c30020c038003d3cfc7f3f1c00f430ce
noncomputable def c54t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c54tl c54tr
noncomputable def c54S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c54t⟩
theorem c54tl_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tl.values = true := by
  decide +kernel
theorem c54tr_closed : every (GhostNGram.checkLocal c54M c54S 2) c54tr.values = true := by
  decide +kernel
theorem c54t_closed : every (GhostNGram.checkLocal c54M c54S 2) c54t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c54tl c54tr (by decide +kernel) c54tl_closed c54tr_closed
noncomputable def c54 : VerifiedNonhalting4 := ⟨c54M,
  GhostNGram.check_neverHalts c54M c54S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c54t_closed)⟩
noncomputable def c55M : Machine 4 := unpackMachine4 5262053217
noncomputable def c55tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0fc433f1c0fc700f100fc4c3f1c00c7c0f0000c700f0000c000f0303c000f1
noncomputable def c55tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3003fc00fc000cf0cefc338c0030c33830020c038003d3cfc7f3f1c00f730ce
noncomputable def c55t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c55tl c55tr
noncomputable def c55S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c55t⟩
theorem c55tl_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tl.values = true := by
  decide +kernel
theorem c55tr_closed : every (GhostNGram.checkLocal c55M c55S 2) c55tr.values = true := by
  decide +kernel
theorem c55t_closed : every (GhostNGram.checkLocal c55M c55S 2) c55t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c55tl c55tr (by decide +kernel) c55tl_closed c55tr_closed
noncomputable def c55 : VerifiedNonhalting4 := ⟨c55M,
  GhostNGram.check_neverHalts c55M c55S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c55t_closed)⟩
noncomputable def c56M : Machine 4 := unpackMachine4 21902053217
noncomputable def c56tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c70031003c4c0f0000c000f0c03c3c0f0
noncomputable def c56tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc4c3f1f0fc403f1cc3c4f0f1fc3c703f1
noncomputable def c56tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c56tll c56tlr
noncomputable def c56tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00ffc003300fff0cecc338f0ce3000ff00e0c038f00ec00f4f3f1fcfc4003d0c00830ce
noncomputable def c56t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c56tl c56tr
noncomputable def c56S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c56t⟩
theorem c56tll_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tll.values = true := by
  decide +kernel
theorem c56tlr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tlr.values = true := by
  decide +kernel
theorem c56tl_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c56tll c56tlr (by decide +kernel) c56tll_closed c56tlr_closed
theorem c56tr_closed : every (GhostNGram.checkLocal c56M c56S 2) c56tr.values = true := by
  decide +kernel
theorem c56t_closed : every (GhostNGram.checkLocal c56M c56S 2) c56t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c56tl c56tr (by decide +kernel) c56tl_closed c56tr_closed
noncomputable def c56 : VerifiedNonhalting4 := ⟨c56M,
  GhostNGram.check_neverHalts c56M c56S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c56t_closed)⟩
noncomputable def c57M : Machine 4 := unpackMachine4 142061217
noncomputable def c57t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03b003c0f4c023038cf1f3c40f100c0031c3c403d
noncomputable def c57S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c57t⟩
theorem c57t_closed : every (GhostNGram.checkLocal c57M c57S 1) c57t.values = true := by
  decide +kernel
noncomputable def c57 : VerifiedNonhalting4 := ⟨c57M,
  GhostNGram.check_neverHalts c57M c57S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c57t_closed)⟩
noncomputable def c58M : Machine 4 := unpackMachine4 1422069217
noncomputable def c58tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c73313cc403100c033003c0331
noncomputable def c58tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300b33d3cf703d0fc73f100f433d
noncomputable def c58tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c58tll c58tlr
noncomputable def c58tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3f00f0c3f0c3c00f303003f0ce3c380cef3080c2c308cc23038cce
noncomputable def c58t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c58tl c58tr
noncomputable def c58S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c58t⟩
theorem c58tll_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tll.values = true := by
  decide +kernel
theorem c58tlr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tlr.values = true := by
  decide +kernel
theorem c58tl_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c58tll c58tlr (by decide +kernel) c58tll_closed c58tlr_closed
theorem c58tr_closed : every (GhostNGram.checkLocal c58M c58S 1) c58tr.values = true := by
  decide +kernel
theorem c58t_closed : every (GhostNGram.checkLocal c58M c58S 1) c58t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c58tl c58tr (by decide +kernel) c58tl_closed c58tr_closed
noncomputable def c58 : VerifiedNonhalting4 := ⟨c58M,
  GhostNGram.check_neverHalts c58M c58S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c58t_closed)⟩
noncomputable def c59M : Machine 4 := unpackMachine4 14222069217
noncomputable def c59tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cc43f3103cc4c3310ccc70f3100cc43ff0c00c43cf0000c030f00cfc30331
noncomputable def c59tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0ff40ffd0fcf70f3d33cf403fd0ccf7033d30cf7003dc03c4003d00cf40f3d
noncomputable def c59tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c59tll c59tlr
noncomputable def c59trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f30833c20f30b0cc23330b3cc23c30830c2cc30b00c20c00800c2303080cc2
noncomputable def c59trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03cff0cce0c0380cce3000c3fc2cff0b0fc23cf080fc233f08ffc2
noncomputable def c59tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c59trl c59trr
noncomputable def c59t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200701) c59tl c59tr
noncomputable def c59S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xccc00), c59t⟩
theorem c59tll_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tll.values = true := by
  decide +kernel
theorem c59tlr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tlr.values = true := by
  decide +kernel
theorem c59tl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c59tll c59tlr (by decide +kernel) c59tll_closed c59tlr_closed
theorem c59trl_closed : every (GhostNGram.checkLocal c59M c59S 2) c59trl.values = true := by
  decide +kernel
theorem c59trr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59trr.values = true := by
  decide +kernel
theorem c59tr_closed : every (GhostNGram.checkLocal c59M c59S 2) c59tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c59trl c59trr (by decide +kernel) c59trl_closed c59trr_closed
theorem c59t_closed : every (GhostNGram.checkLocal c59M c59S 2) c59t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200701) c59tl c59tr (by decide +kernel) c59tl_closed c59tr_closed
noncomputable def c59 : VerifiedNonhalting4 := ⟨c59M,
  GhostNGram.check_neverHalts c59M c59S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c59t_closed)⟩
noncomputable def c60M : Machine 4 := unpackMachine4 142077217
noncomputable def c60t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30ccc3303b003030c03dc0f40f100c0031c3c4c02
noncomputable def c60S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c60t⟩
theorem c60t_closed : every (GhostNGram.checkLocal c60M c60S 1) c60t.values = true := by
  decide +kernel
noncomputable def c60 : VerifiedNonhalting4 := ⟨c60M,
  GhostNGram.check_neverHalts c60M c60S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c60t_closed)⟩
noncomputable def c61M : Machine 4 := unpackMachine4 7822245217
noncomputable def c61tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f1cc3c700f1303c7c0f1f00c30031000c30030300c000f1
noncomputable def c61tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc003cc003f000c000fcc038f00efc3c430020c03bf00e
noncomputable def c61t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c61tl c61tr
noncomputable def c61S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c61t⟩
theorem c61tl_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tl.values = true := by
  decide +kernel
theorem c61tr_closed : every (GhostNGram.checkLocal c61M c61S 2) c61tr.values = true := by
  decide +kernel
theorem c61t_closed : every (GhostNGram.checkLocal c61M c61S 2) c61t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c61tl c61tr (by decide +kernel) c61tl_closed c61tr_closed
noncomputable def c61 : VerifiedNonhalting4 := ⟨c61M,
  GhostNGram.check_neverHalts c61M c61S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c61t_closed)⟩
noncomputable def c62M : Machine 4 := unpackMachine4 9102293217
noncomputable def c62tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2e9cc50e520a0000c08002800050e2aa12d6b2e4002cb4eaa92aa06d6b2e40556a4ebc10154033ae8400039832810001ad39854aa400002810000000060000069cc1800000000ca040029b4eaa9
noncomputable def c62tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xaa84b527670155a969d7caa81b52767000b2d69d5c0556b4e833000a6d69d5c05500da75f0154000100d50c80da96a5433a96a5a805a80dad3a2aae6d4b4e8aabcb52d3a016ba96b4e8aa40006717
noncomputable def c62t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733231476026) c62tl c62tr
noncomputable def c62S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x25ad1b5ad4b4036a5a91b52d69da7300030000), (unpackWindows 5 3 5 0x1550015455200028000), c62t⟩
theorem c62tl_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tl.values = true := by
  decide +kernel
theorem c62tr_closed : every (GhostNGram.checkLocal c62M c62S 2) c62tr.values = true := by
  decide +kernel
theorem c62t_closed : every (GhostNGram.checkLocal c62M c62S 2) c62t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733231476026) c62tl c62tr (by decide +kernel) c62tl_closed c62tr_closed
noncomputable def c62 : VerifiedNonhalting4 := ⟨c62M,
  GhostNGram.check_neverHalts c62M c62S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c62t_closed)⟩
noncomputable def c63M : Machine 4 := unpackMachine4 9102373217
noncomputable def c63tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x520a0000c08002800050e0154033aa840029ace9a9000b67426a400039a32810000eb39a54aa400002810000000060000059cd1800000000ca040005ace695
noncomputable def c63tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x29ad674f01540359d5c0553ace83701556b3a0dc002d9d674f01676b3ad0805500004032aaa001ace805980d6b3a0166eb3ad08aa40006717
noncomputable def c63t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 765252878) c63tl c63tr
noncomputable def c63S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x35ad675806b5ace759d67340030000), (unpackWindows 4 3 5 0x15455200028000), c63t⟩
theorem c63tl_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tl.values = true := by
  decide +kernel
theorem c63tr_closed : every (GhostNGram.checkLocal c63M c63S 2) c63tr.values = true := by
  decide +kernel
theorem c63t_closed : every (GhostNGram.checkLocal c63M c63S 2) c63t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 765252878) c63tl c63tr (by decide +kernel) c63tl_closed c63tr_closed
noncomputable def c63 : VerifiedNonhalting4 := ⟨c63M,
  GhostNGram.check_neverHalts c63M c63S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c63t_closed)⟩
noncomputable def c64M : Machine 4 := unpackMachine4 14222293217
noncomputable def c64tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4c330f0cc300310c0c00330000c0c030f00c30330
noncomputable def c64tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf1c33c4ccf1f33c7f0f10c3c730f13c3c40cf1
noncomputable def c64tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c64tll c64tlr
noncomputable def c64trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00e0c008300e3c03800cd3f3c7fcf1c003700cd
noncomputable def c64trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003f3030fc0c3000fcc003ccc38f30efcc3bc003
noncomputable def c64tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c64trl c64trr
noncomputable def c64t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c64tl c64tr
noncomputable def c64S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c64t⟩
theorem c64tll_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tll.values = true := by
  decide +kernel
theorem c64tlr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tlr.values = true := by
  decide +kernel
theorem c64tl_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c64tll c64tlr (by decide +kernel) c64tll_closed c64tlr_closed
theorem c64trl_closed : every (GhostNGram.checkLocal c64M c64S 2) c64trl.values = true := by
  decide +kernel
theorem c64trr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64trr.values = true := by
  decide +kernel
theorem c64tr_closed : every (GhostNGram.checkLocal c64M c64S 2) c64tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c64trl c64trr (by decide +kernel) c64trl_closed c64trr_closed
theorem c64t_closed : every (GhostNGram.checkLocal c64M c64S 2) c64t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c64tl c64tr (by decide +kernel) c64tl_closed c64tr_closed
noncomputable def c64 : VerifiedNonhalting4 := ⟨c64M,
  GhostNGram.check_neverHalts c64M c64S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c64t_closed)⟩
noncomputable def c65M : Machine 4 := unpackMachine4 14222309217
noncomputable def c65tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30331c00c403310ffc033f0ccfc33ff00f3c030f0cc3c03330000c030300fcc33cf0
noncomputable def c65tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcd03f370fcdc0f370ccd00f34c3cdc033700f100334cf3103cc70f31003c40ccd
noncomputable def c65tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c65tll c65tlr
noncomputable def c65trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fc2ccf083fc2cf30b30c20f30833c20fc0b0f0233c08c30200c0b030203c0830c2
noncomputable def c65trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf3f03cff0f3fc0cff0c3f00cfcc33fc00fc3c03000ff0c033000c0c033300c0c3f
noncomputable def c65tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c65trl c65trr
noncomputable def c65t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c65tl c65tr
noncomputable def c65S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xccc00), c65t⟩
theorem c65tll_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tll.values = true := by
  decide +kernel
theorem c65tlr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tlr.values = true := by
  decide +kernel
theorem c65tl_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c65tll c65tlr (by decide +kernel) c65tll_closed c65tlr_closed
theorem c65trl_closed : every (GhostNGram.checkLocal c65M c65S 2) c65trl.values = true := by
  decide +kernel
theorem c65trr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65trr.values = true := by
  decide +kernel
theorem c65tr_closed : every (GhostNGram.checkLocal c65M c65S 2) c65tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c65trl c65trr (by decide +kernel) c65trl_closed c65trr_closed
theorem c65t_closed : every (GhostNGram.checkLocal c65M c65S 2) c65t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c65tl c65tr (by decide +kernel) c65tl_closed c65tr_closed
noncomputable def c65 : VerifiedNonhalting4 := ⟨c65M,
  GhostNGram.check_neverHalts c65M c65S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c65t_closed)⟩
noncomputable def c66M : Machine 4 := unpackMachine4 14222317217
noncomputable def c66t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f3c0c03f0c0cc0ec00f303c3370f1033403100c0c3003c4c02
noncomputable def c66S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c66t⟩
theorem c66t_closed : every (GhostNGram.checkLocal c66M c66S 1) c66t.values = true := by
  decide +kernel
noncomputable def c66 : VerifiedNonhalting4 := ⟨c66M,
  GhostNGram.check_neverHalts c66M c66S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c66t_closed)⟩
noncomputable def c67M : Machine 4 := unpackMachine4 14222381217
noncomputable def c67tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f100c0c3000c70f1
noncomputable def c67tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff00300fcccec3f4c02303bcce
noncomputable def c67t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c67tl c67tr
noncomputable def c67S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c67t⟩
theorem c67tl_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tl.values = true := by
  decide +kernel
theorem c67tr_closed : every (GhostNGram.checkLocal c67M c67S 1) c67tr.values = true := by
  decide +kernel
theorem c67t_closed : every (GhostNGram.checkLocal c67M c67S 1) c67t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c67tl c67tr (by decide +kernel) c67tl_closed c67tr_closed
noncomputable def c67 : VerifiedNonhalting4 := ⟨c67M,
  GhostNGram.check_neverHalts c67M c67S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c67t_closed)⟩
noncomputable def c68M : Machine 4 := unpackMachine4 14222397217
noncomputable def c68t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f3f0c03f0f0cc0ec00f3c3c3f70f103f403100c0c3003c4c02
noncomputable def c68S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c68t⟩
theorem c68t_closed : every (GhostNGram.checkLocal c68M c68S 1) c68t.values = true := by
  decide +kernel
noncomputable def c68 : VerifiedNonhalting4 := ⟨c68M,
  GhostNGram.check_neverHalts c68M c68S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c68t_closed)⟩
noncomputable def c69M : Machine 4 := unpackMachine4 20622261217
noncomputable def c69tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff100373f1c3c43f13fc7cf000c70f000c00f033c00f1
noncomputable def c69tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f333bccec00ffcd300b3cdc3343cd3f34c0e
noncomputable def c69t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c69tl c69tr
noncomputable def c69S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c69t⟩
theorem c69tl_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tl.values = true := by
  decide +kernel
theorem c69tr_closed : every (GhostNGram.checkLocal c69M c69S 1) c69tr.values = true := by
  decide +kernel
theorem c69t_closed : every (GhostNGram.checkLocal c69M c69S 1) c69t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c69tl c69tr (by decide +kernel) c69tl_closed c69tr_closed
noncomputable def c69 : VerifiedNonhalting4 := ⟨c69M,
  GhostNGram.check_neverHalts c69M c69S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c69t_closed)⟩
noncomputable def c70M : Machine 4 := unpackMachine4 20622269217
noncomputable def c70tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff1c3c43f1cfc7cf000c70f000c00f033c00f1
noncomputable def c70tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f333bccec00cc0e033bfcdcf34fcd300b0ce
noncomputable def c70t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c70tl c70tr
noncomputable def c70S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c70t⟩
theorem c70tl_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tl.values = true := by
  decide +kernel
theorem c70tr_closed : every (GhostNGram.checkLocal c70M c70S 1) c70tr.values = true := by
  decide +kernel
theorem c70t_closed : every (GhostNGram.checkLocal c70M c70S 1) c70t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c70tl c70tr (by decide +kernel) c70tl_closed c70tr_closed
noncomputable def c70 : VerifiedNonhalting4 := ⟨c70M,
  GhostNGram.check_neverHalts c70M c70S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c70t_closed)⟩
noncomputable def c71M : Machine 4 := unpackMachine4 20622277217
noncomputable def c71tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc73f13fc70f100c40f10fc4ff00fc33f033c003003c30f0f3c3ff0
noncomputable def c71tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03fc00c03f03fcfce333bcce300b3cd3f37fcd303bfce
noncomputable def c71t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c71tl c71tr
noncomputable def c71S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c71t⟩
theorem c71tl_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tl.values = true := by
  decide +kernel
theorem c71tr_closed : every (GhostNGram.checkLocal c71M c71S 1) c71tr.values = true := by
  decide +kernel
theorem c71t_closed : every (GhostNGram.checkLocal c71M c71S 1) c71t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c71tl c71tr (by decide +kernel) c71tl_closed c71tr_closed
noncomputable def c71 : VerifiedNonhalting4 := ⟨c71M,
  GhostNGram.check_neverHalts c71M c71S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c71t_closed)⟩
noncomputable def c72M : Machine 4 := unpackMachine4 20622301217
noncomputable def c72tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x299f7aa9000199b1854000433361500013630a0400000032810001078ca04000666c281000b38666a005a80d99a8000ac8666a00004e0f18000000000600000320f1800154033ee80aa40000281
noncomputable def c72tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x556670cbf2d54001b2fc0554d90cbf00013641e5c05500004032a900019e5c0006670797000b0cce0c8002e66c832000a6cce0c8002b20f50e520a0000c08002800050e000b383d43805a80cf55e
noncomputable def c72t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 699610709) c72tl c72tr
noncomputable def c72S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4e19643203661999b33cce13642707b20f019f99b00030000), (unpackWindows 5 3 5 0xb5015455200028000), c72t⟩
theorem c72tl_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tl.values = true := by
  decide +kernel
theorem c72tr_closed : every (GhostNGram.checkLocal c72M c72S 2) c72tr.values = true := by
  decide +kernel
theorem c72t_closed : every (GhostNGram.checkLocal c72M c72S 2) c72t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 699610709) c72tl c72tr (by decide +kernel) c72tl_closed c72tr_closed
noncomputable def c72 : VerifiedNonhalting4 := ⟨c72M,
  GhostNGram.check_neverHalts c72M c72S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c72t_closed)⟩
noncomputable def c73M : Machine 4 := unpackMachine4 20622309217
noncomputable def c73tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf03f3c0ccf0033c30cf00f3c030f0cc3c300f0000c000f0303c0f0f0
noncomputable def c73tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf100fc400f1c3cc4cf31c03c7033130cc4cc31300c70c3100cc40f31
noncomputable def c73tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c73tlll c73tllr
noncomputable def c73tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cdc0f340ccd0033700cdc33370c0dc0c3733f130fc433f1c00370f0d
noncomputable def c73tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3302ccc0b0302cf008030230c0b300233008c0020cf3733cd0c0083c02
noncomputable def c73tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c73tlrl c73tlrr
noncomputable def c73tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c73tll c73tlr
noncomputable def c73trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0e0cc3b33c2cf30833c20c03830c2cc3083f02c3c08cf02cfc083cc2
noncomputable def c73trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330030300cc003cf338fcce0c00f30ce3c3383f0ec3c38cf0e0c3383cce
noncomputable def c73trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c73trll c73trlr
noncomputable def c73trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3003f300fcc3c300f0f03c3000fccf033030f3c033300c3c0330c0cccc3
noncomputable def c73trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33cffcf3ff0cfc0f3fc3cfc033fc0cfccc3f030ff0c3ff30fcc33f
noncomputable def c73trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245823) c73trrl c73trrr
noncomputable def c73tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199683) c73trl c73trr
noncomputable def c73t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c73tl c73tr
noncomputable def c73S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 6 3 2 0x3f30ccc00), c73t⟩
theorem c73tlll_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tlll.values = true := by
  decide +kernel
theorem c73tllr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tllr.values = true := by
  decide +kernel
theorem c73tll_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c73tlll c73tllr (by decide +kernel) c73tlll_closed c73tllr_closed
theorem c73tlrl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tlrl.values = true := by
  decide +kernel
theorem c73tlrr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tlrr.values = true := by
  decide +kernel
theorem c73tlr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c73tlrl c73tlrr (by decide +kernel) c73tlrl_closed c73tlrr_closed
theorem c73tl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c73tll c73tlr (by decide +kernel) c73tll_closed c73tlr_closed
theorem c73trll_closed : every (GhostNGram.checkLocal c73M c73S 2) c73trll.values = true := by
  decide +kernel
theorem c73trlr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73trlr.values = true := by
  decide +kernel
theorem c73trl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c73trll c73trlr (by decide +kernel) c73trll_closed c73trlr_closed
theorem c73trrl_closed : every (GhostNGram.checkLocal c73M c73S 2) c73trrl.values = true := by
  decide +kernel
theorem c73trrr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73trrr.values = true := by
  decide +kernel
theorem c73trr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245823) c73trrl c73trrr (by decide +kernel) c73trrl_closed c73trrr_closed
theorem c73tr_closed : every (GhostNGram.checkLocal c73M c73S 2) c73tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199683) c73trl c73trr (by decide +kernel) c73trl_closed c73trr_closed
theorem c73t_closed : every (GhostNGram.checkLocal c73M c73S 2) c73t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c73tl c73tr (by decide +kernel) c73tl_closed c73tr_closed
noncomputable def c73 : VerifiedNonhalting4 := ⟨c73M,
  GhostNGram.check_neverHalts c73M c73S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c73t_closed)⟩
noncomputable def c74M : Machine 4 := unpackMachine4 20622317217
noncomputable def c74tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c33cf0033c30cf0333c030f0cc3c300f0000c000f0303c0f0f0
noncomputable def c74tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303cd30f3433f1ccfc403cd00fc703f1c00c400f1c03c4c3f1
noncomputable def c74tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c74tll c74tlr
noncomputable def c74trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00303c0c3ccecf338fcce0c33b30ceccf3430020c038f0ce
noncomputable def c74trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3ff3cffc03f03cff0f3f000ff003f33c0c3f03cfc0cc03f
noncomputable def c74tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200451) c74trl c74trr
noncomputable def c74t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c74tl c74tr
noncomputable def c74S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 6 3 2 0x3f30ccc00), c74t⟩
theorem c74tll_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tll.values = true := by
  decide +kernel
theorem c74tlr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tlr.values = true := by
  decide +kernel
theorem c74tl_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c74tll c74tlr (by decide +kernel) c74tll_closed c74tlr_closed
theorem c74trl_closed : every (GhostNGram.checkLocal c74M c74S 2) c74trl.values = true := by
  decide +kernel
theorem c74trr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74trr.values = true := by
  decide +kernel
theorem c74tr_closed : every (GhostNGram.checkLocal c74M c74S 2) c74tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200451) c74trl c74trr (by decide +kernel) c74trl_closed c74trr_closed
theorem c74t_closed : every (GhostNGram.checkLocal c74M c74S 2) c74t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c74tl c74tr (by decide +kernel) c74tl_closed c74tr_closed
noncomputable def c74 : VerifiedNonhalting4 := ⟨c74M,
  GhostNGram.check_neverHalts c74M c74S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c74t_closed)⟩
noncomputable def c75M : Machine 4 := unpackMachine4 20622349217
noncomputable def c75tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc40f1c3c43f133c3cf000c00f0c3c0031
noncomputable def c75tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fcccef33b003fff4c020ff73fd3ff4c0e
noncomputable def c75t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c75tl c75tr
noncomputable def c75S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c75t⟩
theorem c75tl_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tl.values = true := by
  decide +kernel
theorem c75tr_closed : every (GhostNGram.checkLocal c75M c75S 1) c75tr.values = true := by
  decide +kernel
theorem c75t_closed : every (GhostNGram.checkLocal c75M c75S 1) c75t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c75tl c75tr (by decide +kernel) c75tl_closed c75tr_closed
noncomputable def c75 : VerifiedNonhalting4 := ⟨c75M,
  GhostNGram.check_neverHalts c75M c75S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c75t_closed)⟩
noncomputable def c76M : Machine 4 := unpackMachine4 20622381217
noncomputable def c76tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc40f1c3c73f1ffc3cf03fc30f000c00f033c0031
noncomputable def c76tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff00fffcec00f03ff338c0e333bffdcff4ffd3008fce
noncomputable def c76t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c76tl c76tr
noncomputable def c76S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c76t⟩
theorem c76tl_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tl.values = true := by
  decide +kernel
theorem c76tr_closed : every (GhostNGram.checkLocal c76M c76S 1) c76tr.values = true := by
  decide +kernel
theorem c76t_closed : every (GhostNGram.checkLocal c76M c76S 1) c76t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c76tl c76tr (by decide +kernel) c76tl_closed c76tr_closed
noncomputable def c76 : VerifiedNonhalting4 := ⟨c76M,
  GhostNGram.check_neverHalts c76M c76S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c76t_closed)⟩
noncomputable def c77M : Machine 4 := unpackMachine4 20622389217
noncomputable def c77tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf00f3c0f0f0033c30cf0303c030f0000c000f0c03c330f0
noncomputable def c77tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff0c00c4cff00ffc33ff03cfc00ff03f3c033f0ccfc30ff0
noncomputable def c77tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c77tlll c77tllr
noncomputable def c77tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff1cffc40ff1c3fc4cff130fc433f1c03c403f1c0fc733f1
noncomputable def c77tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc008cffd0fff73ffdccff40ffdc0ff4c3fd0cff70ffd
noncomputable def c77tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c77tlrl c77tlrr
noncomputable def c77tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c77tll c77tlr
noncomputable def c77trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cce3f33b30ce3c3383ccecff08300ec3f08cfc20ff0830ce
noncomputable def c77trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03c3c0f3fce3ff38c003c3f38cfceccf38f3ce03f383fce
noncomputable def c77trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c77trll c77trlr
noncomputable def c77trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf3f303fc0f3fc3cfccf3fc00fcc03f0fc0f3f03000ffc03f
noncomputable def c77trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3ffc0fffc3ffccfffc0ffcc3ff333ffccff00fffc3ff
noncomputable def c77trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246015) c77trrl c77trrr
noncomputable def c77tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52995) c77trl c77trr
noncomputable def c77t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c77tl c77tr
noncomputable def c77S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 6 3 2 0x3f30ccc00), c77t⟩
theorem c77tlll_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tlll.values = true := by
  decide +kernel
theorem c77tllr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tllr.values = true := by
  decide +kernel
theorem c77tll_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c77tlll c77tllr (by decide +kernel) c77tlll_closed c77tllr_closed
theorem c77tlrl_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tlrl.values = true := by
  decide +kernel
theorem c77tlrr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tlrr.values = true := by
  decide +kernel
theorem c77tlr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c77tlrl c77tlrr (by decide +kernel) c77tlrl_closed c77tlrr_closed
theorem c77tl_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c77tll c77tlr (by decide +kernel) c77tll_closed c77tlr_closed
theorem c77trll_closed : every (GhostNGram.checkLocal c77M c77S 2) c77trll.values = true := by
  decide +kernel
theorem c77trlr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77trlr.values = true := by
  decide +kernel
theorem c77trl_closed : every (GhostNGram.checkLocal c77M c77S 2) c77trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c77trll c77trlr (by decide +kernel) c77trll_closed c77trlr_closed
theorem c77trrl_closed : every (GhostNGram.checkLocal c77M c77S 2) c77trrl.values = true := by
  decide +kernel
theorem c77trrr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77trrr.values = true := by
  decide +kernel
theorem c77trr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246015) c77trrl c77trrr (by decide +kernel) c77trrl_closed c77trrr_closed
theorem c77tr_closed : every (GhostNGram.checkLocal c77M c77S 2) c77tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52995) c77trl c77trr (by decide +kernel) c77trl_closed c77trr_closed
theorem c77t_closed : every (GhostNGram.checkLocal c77M c77S 2) c77t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c77tl c77tr (by decide +kernel) c77tl_closed c77tr_closed
noncomputable def c77 : VerifiedNonhalting4 := ⟨c77M,
  GhostNGram.check_neverHalts c77M c77S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c77t_closed)⟩
noncomputable def c78M : Machine 4 := unpackMachine4 20622397217
noncomputable def c78tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc330f03c3c0c0f0000c000f0c03c030f0
noncomputable def c78tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00c73ff03ffc0cff03cfc00ff0c3fc03ff0
noncomputable def c78tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c78tlll c78tllr
noncomputable def c78tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccff4c3fd0cff403fd0ffc73ff1c0ff70ff1ccfc40ff130fc700f100fc703f10cfc4cff1
noncomputable def c78tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c78tll c78tlr
noncomputable def c78trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3000f3fce3ff38f3ce0cf3b33ce0ff3b30ce0c03830cecfff70ffd33ff43ffd0c008f0ce
noncomputable def c78trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3fff0fff33fffc3fff03fcc3ff03fffc03fc00fcc03fcff0f0fc333f0c3fc3000fcc0ff
noncomputable def c78tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4035) c78trl c78trr
noncomputable def c78t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c78tl c78tr
noncomputable def c78S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c78t⟩
theorem c78tlll_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tlll.values = true := by
  decide +kernel
theorem c78tllr_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tllr.values = true := by
  decide +kernel
theorem c78tll_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c78tlll c78tllr (by decide +kernel) c78tlll_closed c78tllr_closed
theorem c78tlr_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tlr.values = true := by
  decide +kernel
theorem c78tl_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c78tll c78tlr (by decide +kernel) c78tll_closed c78tlr_closed
theorem c78trl_closed : every (GhostNGram.checkLocal c78M c78S 2) c78trl.values = true := by
  decide +kernel
theorem c78trr_closed : every (GhostNGram.checkLocal c78M c78S 2) c78trr.values = true := by
  decide +kernel
theorem c78tr_closed : every (GhostNGram.checkLocal c78M c78S 2) c78tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4035) c78trl c78trr (by decide +kernel) c78trl_closed c78trr_closed
theorem c78t_closed : every (GhostNGram.checkLocal c78M c78S 2) c78t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c78tl c78tr (by decide +kernel) c78tl_closed c78tr_closed
noncomputable def c78 : VerifiedNonhalting4 := ⟨c78M,
  GhostNGram.check_neverHalts c78M c78S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c78t_closed)⟩
noncomputable def c79M : Machine 4 := unpackMachine4 21902245217
noncomputable def c79t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f303bc0ec00ccf1f3c40f100c0031c3c4c02
noncomputable def c79S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c79t⟩
theorem c79t_closed : every (GhostNGram.checkLocal c79M c79S 1) c79t.values = true := by
  decide +kernel
noncomputable def c79 : VerifiedNonhalting4 := ⟨c79M,
  GhostNGram.check_neverHalts c79M c79S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c79t_closed)⟩
noncomputable def c80M : Machine 4 := unpackMachine4 23182245217
noncomputable def c80tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0c20c00800c2c030b00f1000c30031003c4c0f1
noncomputable def c80tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003f0cc0f3303000ff0303cc038c00300c0cc303
noncomputable def c80t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c80tl c80tr
noncomputable def c80S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c80t⟩
theorem c80tl_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tl.values = true := by
  decide +kernel
theorem c80tr_closed : every (GhostNGram.checkLocal c80M c80S 2) c80tr.values = true := by
  decide +kernel
theorem c80t_closed : every (GhostNGram.checkLocal c80M c80S 2) c80t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c80tl c80tr (by decide +kernel) c80tl_closed c80tr_closed
noncomputable def c80 : VerifiedNonhalting4 := ⟨c80M,
  GhostNGram.check_neverHalts c80M c80S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c80t_closed)⟩
noncomputable def c81M : Machine 4 := unpackMachine4 24462253217
noncomputable def c81t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03fc30f003030ccc3300800dc0340f100c0031c3c4c0e
noncomputable def c81S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c81t⟩
theorem c81t_closed : every (GhostNGram.checkLocal c81M c81S 1) c81t.values = true := by
  decide +kernel
noncomputable def c81 : VerifiedNonhalting4 := ⟨c81M,
  GhostNGram.check_neverHalts c81M c81S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c81t_closed)⟩
noncomputable def c82M : Machine 4 := unpackMachine4 24462293217
noncomputable def c82tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3c4000dcc3c7c0f10c3c4f0f1c03c70031003c4c030000c30030f00c0c0f1
noncomputable def c82tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc00fcc0c30030f00c3f030ff00e3000f300e0c008300e3c03bc003
noncomputable def c82t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c82tl c82tr
noncomputable def c82S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c82t⟩
theorem c82tl_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tl.values = true := by
  decide +kernel
theorem c82tr_closed : every (GhostNGram.checkLocal c82M c82S 2) c82tr.values = true := by
  decide +kernel
theorem c82t_closed : every (GhostNGram.checkLocal c82M c82S 2) c82t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c82tl c82tr (by decide +kernel) c82tl_closed c82tr_closed
noncomputable def c82 : VerifiedNonhalting4 := ⟨c82M,
  GhostNGram.check_neverHalts c82M c82S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c82t_closed)⟩
noncomputable def c83M : Machine 4 := unpackMachine4 20622597217
noncomputable def c83tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3334ff1ffc43f103c70f1cfc7ff0cfc0ff0f3c0030f0c0cf00fc0031
noncomputable def c83tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03fff3b00303ffcce3038cceff343cdcf34fcd30c8fce
noncomputable def c83t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c83tl c83tr
noncomputable def c83S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c83t⟩
theorem c83tl_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tl.values = true := by
  decide +kernel
theorem c83tr_closed : every (GhostNGram.checkLocal c83M c83S 1) c83tr.values = true := by
  decide +kernel
theorem c83t_closed : every (GhostNGram.checkLocal c83M c83S 1) c83t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c83tl c83tr (by decide +kernel) c83tl_closed c83tr_closed
noncomputable def c83 : VerifiedNonhalting4 := ⟨c83M,
  GhostNGram.check_neverHalts c83M c83S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c83t_closed)⟩
noncomputable def c84M : Machine 4 := unpackMachine4 142613257
noncomputable def c84t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec00f0f13334c32cc3003100c3c300c300f1
noncomputable def c84S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c84t⟩
theorem c84t_closed : every (GhostNGram.checkLocal c84M c84S 1) c84t.values = true := by
  decide +kernel
noncomputable def c84 : VerifiedNonhalting4 := ⟨c84M,
  GhostNGram.check_neverHalts c84M c84S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c84t_closed)⟩
noncomputable def c85M : Machine 4 := unpackMachine4 142613277
noncomputable def c85tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x14e21a45a45215388003692142125c00da44a0849700000a0c0000000000c008147000003005ca1c00000c00538800369214
noncomputable def c85tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x615391691848525ca0000da1d005391691848400000000c5013a138368c7d8053880000050154e2000001404e2050000da1d
noncomputable def c85tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 373320320454984) c85tll c85tlr
noncomputable def c85tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x3a138369161ad854e0000080385d3800da60cce85d0da30e7e54e85a45a3918e2120000d76a005380000200ce61500000e0e4972800001c08000500000e0e74e60000355a553a168c7dd3984e6000da3114e2120da45a5d3881400001c0853a169168e46
noncomputable def c85t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91952712768825) c85tl c85tr
noncomputable def c85S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x6916800da0da44368c0000c0000), (unpackWindows 17 3 6 0x153a114e84e85d74e60849739854e2123a13a174e61538014e49729538814e20e205000140000), c85t⟩
theorem c85tll_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tll.values = true := by
  decide +kernel
theorem c85tlr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tlr.values = true := by
  decide +kernel
theorem c85tl_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 373320320454984) c85tll c85tlr (by decide +kernel) c85tll_closed c85tlr_closed
theorem c85tr_closed : every (GhostNGram.checkLocal c85M c85S 2) c85tr.values = true := by
  decide +kernel
theorem c85t_closed : every (GhostNGram.checkLocal c85M c85S 2) c85t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91952712768825) c85tl c85tr (by decide +kernel) c85tl_closed c85tr_closed
noncomputable def c85 : VerifiedNonhalting4 := ⟨c85M,
  GhostNGram.check_neverHalts c85M c85S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c85t_closed)⟩
noncomputable def c86M : Machine 4 := unpackMachine4 142613297
noncomputable def c86tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7f0c00c40f10c3330c00c3030f0c0f0c
noncomputable def c86tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30fc0ec00c0c3f334c32f3c400d3334c0e
noncomputable def c86t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c86tl c86tr
noncomputable def c86S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c86t⟩
theorem c86tl_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tl.values = true := by
  decide +kernel
theorem c86tr_closed : every (GhostNGram.checkLocal c86M c86S 1) c86tr.values = true := by
  decide +kernel
theorem c86t_closed : every (GhostNGram.checkLocal c86M c86S 1) c86t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c86tl c86tr (by decide +kernel) c86tl_closed c86tr_closed
noncomputable def c86 : VerifiedNonhalting4 := ⟨c86M,
  GhostNGram.check_neverHalts c86M c86S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c86t_closed)⟩
noncomputable def c87M : Machine 4 := unpackMachine4 142613337
noncomputable def c87tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1482800391d000b275eaa4aa400002818a900000a0400000032818a9001c9c500550e4eba00000000060105380001802a9001c9c519150e4eba0
noncomputable def c87tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8d5401c98ec05500004036454000100cb55007263b5322000143805a8e4e55eaa98000e3254828000382000a000143991a8e4e55e
noncomputable def c87t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1428288273065) c87tl c87tr
noncomputable def c87S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe439380018000), (unpackWindows 13 3 5 0x3235016aa646aa646aa2d54c8a805545482a90a4140028000), c87t⟩
theorem c87tl_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tl.values = true := by
  decide +kernel
theorem c87tr_closed : every (GhostNGram.checkLocal c87M c87S 2) c87tr.values = true := by
  decide +kernel
theorem c87t_closed : every (GhostNGram.checkLocal c87M c87S 2) c87t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1428288273065) c87tl c87tr (by decide +kernel) c87tl_closed c87tr_closed
noncomputable def c87 : VerifiedNonhalting4 := ⟨c87M,
  GhostNGram.check_neverHalts c87M c87S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c87t_closed)⟩
noncomputable def c88M : Machine 4 := unpackMachine4 142613357
noncomputable def c88tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x68f64328a2970531a5ca7123c68f6400032971a3d900328a5c14c2000dc4850531a0ca7123c0000000000c0081470000030000001c4940c00531a28a7123c
noncomputable def c88tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x68f64a5d72971a3d928a5ca5c68f6572972971a3d90d75ca5c68f6575ca2971a3d90035ca5c68f65728a2971a3d90d728a5c68f64a5ca2971a3d90ca5ca5c
noncomputable def c88tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 461628061682268) c88tlll c88tllr
noncomputable def c88tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x15f4432975dc0c851297297703214575ca5dc057d10035d77032144a28a5dc0c8515ca297703214400035dc0c8510032977032144328a5dc0c8510d729770
noncomputable def c88tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xc5010053035dc4a10014c2977128414c200000140457d15d75d77015f4572975dc057d10d75d77015f44a5d75dc000055d77127c
noncomputable def c88tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 96555841738608) c88tlrl c88tlrr
noncomputable def c88tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 461628947941980) c88tll c88tlr
noncomputable def c88trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x57ca5d77114532128a5dc4514c8572977114015f0d75dc450001577127cc453210035dc450000177125054c2050000dc1d005303712848453210ca5dc45
noncomputable def c88trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xc68f29729c6531a3ca28a7194c68f5ca29c6531a3c35ca7194c68f00329c6514c6835dc3d24531a29770f4914c6975dc3d24c68f0ca29c65
noncomputable def c88trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1509101526085) c88trll c88trlr
noncomputable def c88trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x57ca5dc4528532128a7114a14c85729c4528015f0d77114a00015c494303853210037114a00530a71285a4c20500000702000140000303853210ca7114a
noncomputable def c88trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x14c5dc49a5331a3ca5d765c8c68f5d75d972005300000200cc68f5ca5d97231a3c00d765c8c68f0ca5d97231a3ca29765c8c68f0d75d972
noncomputable def c88trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1509101605194) c88trrl c88trrr
noncomputable def c88tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 218319050415205) c88trl c88trr
noncomputable def c88t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1228981505) c88tl c88tr
noncomputable def c88S : GhostNGram.Certificate 4 := ⟨(unpackWindows 25 3 6 0x175dc2977035dc5ca70a29c0ca7000dc5d75ca5d70d75d729728a5c32970035dc4945dc4975ca2972835ca5ca28a28a0ca2800ca0000c0000), (unpackWindows 9 3 6 0x53210057c531a31a3c014c14c20c205000140000), c88t⟩
theorem c88tlll_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tlll.values = true := by
  decide +kernel
theorem c88tllr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tllr.values = true := by
  decide +kernel
theorem c88tll_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 461628061682268) c88tlll c88tllr (by decide +kernel) c88tlll_closed c88tllr_closed
theorem c88tlrl_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tlrl.values = true := by
  decide +kernel
theorem c88tlrr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tlrr.values = true := by
  decide +kernel
theorem c88tlr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 96555841738608) c88tlrl c88tlrr (by decide +kernel) c88tlrl_closed c88tlrr_closed
theorem c88tl_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 461628947941980) c88tll c88tlr (by decide +kernel) c88tll_closed c88tlr_closed
theorem c88trll_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trll.values = true := by
  decide +kernel
theorem c88trlr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trlr.values = true := by
  decide +kernel
theorem c88trl_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1509101526085) c88trll c88trlr (by decide +kernel) c88trll_closed c88trlr_closed
theorem c88trrl_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trrl.values = true := by
  decide +kernel
theorem c88trrr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trrr.values = true := by
  decide +kernel
theorem c88trr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1509101605194) c88trrl c88trrr (by decide +kernel) c88trrl_closed c88trrr_closed
theorem c88tr_closed : every (GhostNGram.checkLocal c88M c88S 2) c88tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 218319050415205) c88trl c88trr (by decide +kernel) c88trl_closed c88trr_closed
theorem c88t_closed : every (GhostNGram.checkLocal c88M c88S 2) c88t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1228981505) c88tl c88tr (by decide +kernel) c88tl_closed c88tr_closed
noncomputable def c88 : VerifiedNonhalting4 := ⟨c88M,
  GhostNGram.check_neverHalts c88M c88S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c88t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c90M : Machine 4 := unpackMachine4 142613437
noncomputable def c90tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2e5839bb7433960e6edd0ce58002b740b96006add0ce5801ab7432ca0076894015839bb68285380001800000000060105380001802b1001da250b96000add0
noncomputable def c90tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x339c815bcb10172356f2c59428003b1d0172056f2c4b9c815bcb10000000ca072ca000050d6522000e760ac40000281cb280000a058828003b1d
noncomputable def c90tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1685908896216) c90tll c90tlr
noncomputable def c90trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x19428000382000a000183b2ca0073745cb28000d53588280003822e73376f2c739ccddbcb1ce72356f2c4002cddbcb10173376f2c4ac40073745
noncomputable def c90trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb960073a3bce5801ce8ec0560000403ce5800028af3960003a2b017239b99b8b9c8e6e66ece7200299b8b9c806a66ece7201a99bb39c8e6e66e
noncomputable def c90tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797924435566) c90trl c90trr
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797938400433) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x398e6e00d400280018000), (unpackWindows 12 3 5 0xce725ce405ce594ce585cb00561588650ac4140028000), c90t⟩
theorem c90tll_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tll.values = true := by
  decide +kernel
theorem c90tlr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tlr.values = true := by
  decide +kernel
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1685908896216) c90tll c90tlr (by decide +kernel) c90tll_closed c90tlr_closed
theorem c90trl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trl.values = true := by
  decide +kernel
theorem c90trr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90trr.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797924435566) c90trl c90trr (by decide +kernel) c90trl_closed c90trr_closed
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 2) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797938400433) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 142613457
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7f3c00c733c00c3c300cf0f3c
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cc0ef03bccd33c7cf13334c32
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 142613477
noncomputable def c92tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13cf3f3c00c433c00c3c30f0f333c
noncomputable def c92tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fcf2303bc323337ccd30c8cf2
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c92t⟩
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tl.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tr.values = true := by
  decide +kernel
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 142613497
noncomputable def c93tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cc00330c0cc0fc300f0c33c30ff0c0cc303c0c3f0300c0c00030300c3c030cc0c3cc30
noncomputable def c93tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf33c0ccf3333c30cf0033cc0cf3c33c3c0f0f0f03f3c0f3300ccc33330fccc0fc3c
noncomputable def c93tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246576) c93tlll c93tllr
noncomputable def c93tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3c430f1cc3c700f1f0cc400f1f03c7cc31f00c70c31f3cf00f3cc3cf0cf3cc00c70331
noncomputable def c93tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3030d33037cc0df0037000d300370c0d3f3c43cf1cf3c4ccf1033c70cf1f33c7fcf1
noncomputable def c93tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c93tlrl c93tlrr
noncomputable def c93tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258876) c93tll c93tlr
noncomputable def c93trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3343ccdcf334cccd033370ccdf3334f0cd0c33730cd30337c30d0033700cdf0337f0cd
noncomputable def c93trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00e0c03b300e0f3c830f2cc3cb3cf20ccc83c32cf0c830320cf3733cdcc0cb3332
noncomputable def c93trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c93trll c93trlr
noncomputable def c93trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc303f300ffc03fc00cc003f000ccc033cc38330eccc38fc0e0f03b3c0eff03bf30e
noncomputable def c93trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333c3ff30c33c3cf30fccc30f30cfcc3fc30f30c33c30fc0c3fcc0cc0c30c30cccc3
noncomputable def c93trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246531) c93trrl c93trrr
noncomputable def c93tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c93trl c93trr
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c93t⟩
theorem c93tlll_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tlll.values = true := by
  decide +kernel
theorem c93tllr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tllr.values = true := by
  decide +kernel
theorem c93tll_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246576) c93tlll c93tllr (by decide +kernel) c93tlll_closed c93tllr_closed
theorem c93tlrl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tlrl.values = true := by
  decide +kernel
theorem c93tlrr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tlrr.values = true := by
  decide +kernel
theorem c93tlr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c93tlrl c93tlrr (by decide +kernel) c93tlrl_closed c93tlrr_closed
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258876) c93tll c93tlr (by decide +kernel) c93tll_closed c93tlr_closed
theorem c93trll_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trll.values = true := by
  decide +kernel
theorem c93trlr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trlr.values = true := by
  decide +kernel
theorem c93trl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c93trll c93trlr (by decide +kernel) c93trll_closed c93trlr_closed
theorem c93trrl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trrl.values = true := by
  decide +kernel
theorem c93trrr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trrr.values = true := by
  decide +kernel
theorem c93trr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246531) c93trrl c93trrr (by decide +kernel) c93trrl_closed c93trrr_closed
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c93trl c93trr (by decide +kernel) c93trl_closed c93trr_closed
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 2) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 142613557
noncomputable def c94tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30031c0cf0c33cf0cf0f030000c0c030f00c0033c
noncomputable def c94tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf1033c70cf1333c4f0f1c03c430f1cc3c7f0f1
noncomputable def c94tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c94tll c94tlr
noncomputable def c94trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00ecc33430320c03b000dcf3c4fcf1ff3c430cd
noncomputable def c94trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf030fc0033030ff30e0cc3b330e3cc38c003
noncomputable def c94tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c94trl c94trr
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c94t⟩
theorem c94tll_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tll.values = true := by
  decide +kernel
theorem c94tlr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tlr.values = true := by
  decide +kernel
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c94tll c94tlr (by decide +kernel) c94tll_closed c94tlr_closed
theorem c94trl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trl.values = true := by
  decide +kernel
theorem c94trr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94trr.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c94trl c94trr (by decide +kernel) c94trl_closed c94trr_closed
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 2) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 142613597
noncomputable def c95tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1528d199ba92ab401d18f54828003a1d8a900000a040000003281000b4666ea40550e8cce894543a333a0aa400747940000000060105380001808a9001d1e50aa40000281
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2dd401d24ce37500749339454000100c0550e8fd2394543a3f48c05b8e8c566946e3a31598002800050ebaa4000e345482800038254a200014380550000403
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2382902019645) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe83a300018000), (unpackWindows 13 3 5 0x4a37016f7549528c6ea2dd528a805545482a90a4140028000), c95t⟩
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tl.values = true := by
  decide +kernel
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 2) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 2) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2382902019645) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 142621217
noncomputable def c96tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x162f7bdf20b58bdef7c82d6201bdf200588def7c82d6237bdf20058c9f27b055e2000df200588df27b00000000060105380001800162f7c9ec0058806f7c8
noncomputable def c96tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3df2615000127c98540003e4c2810000f931854aa400726152a900000a0400000032812d6327bdf20058be4f7c82d62f93df20000498c281
noncomputable def c96tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23834064840) c96tll c96tlr
noncomputable def c96trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2be4f945000af7c995405abdef945000b27be51405ac9ef945000a37be51405a8def94501543932e84002be4caa92aae01be514002bdef945
noncomputable def c96trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5ac9f28b20154000100c002bdf28b2016af7ca2c8002c9f28b22aae01ca2c80028df28b2520a0000e08002800050e000af9322c805a8df28b2
noncomputable def c96tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22831638109) c96trl c96trr
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1409420376349) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x93e4f7c86f900727c9f27bdef78def00def9300018000), (unpackWindows 7 3 5 0x555c05a80aa2a90a4140028000), c96t⟩
theorem c96tll_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tll.values = true := by
  decide +kernel
theorem c96tlr_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tlr.values = true := by
  decide +kernel
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23834064840) c96tll c96tlr (by decide +kernel) c96tll_closed c96tlr_closed
theorem c96trl_closed : every (GhostNGram.checkLocal c96M c96S 2) c96trl.values = true := by
  decide +kernel
theorem c96trr_closed : every (GhostNGram.checkLocal c96M c96S 2) c96trr.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 2) c96tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22831638109) c96trl c96trr (by decide +kernel) c96trl_closed c96trr_closed
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 2) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1409420376349) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 142629217
noncomputable def c97tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc334ccd00340f1c3c40cdffc3cf03fc3c3000c0c3033c0031
noncomputable def c97tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c3c3cc38c0e0c3b003ccc8c320cc8032cf34fcdc0c8f32
noncomputable def c97t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c97tl c97tr
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c97t⟩
theorem c97tl_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tl.values = true := by
  decide +kernel
theorem c97tr_closed : every (GhostNGram.checkLocal c97M c97S 1) c97tr.values = true := by
  decide +kernel
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c97tl c97tr (by decide +kernel) c97tl_closed c97tr_closed
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 1422637217
noncomputable def c98t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3f00f0c3ccce30c8c0ec00f3f1c3c43f100c4030f0c00f003c4ccd
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c98t⟩
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  decide +kernel
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 2702637217
noncomputable def c99t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fcc3cc32303b00303c70f100c3c3000c4ccd
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c99t⟩
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 1) c99t.values = true := by
  decide +kernel
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 5262637217
noncomputable def c100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f30fc00cc0e000c0c333370f1003403100c3c3003c4c32
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c100t⟩
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 1) c100t.values = true := by
  decide +kernel
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 7822637217
noncomputable def c101tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1567c1959a99aac000df040000003281520a000e074002c1959a9b3d43832a80aa4000028100000000601053800018001543832a81ea40000281
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7cd401c2cccaa400706177a9001c185cb350070b33b3e638315580550000403000a0001439567800050e0166383155acf50000403
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1409420362626) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe038300018000), (unpackWindows 13 3 5 0x4d56b3e602cd567be6a2cd567a80553d482a90a4140028000), c101t⟩
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tl.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 2) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 2) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1409420362626) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 9102637217
noncomputable def c102tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5dc6318d044f718c6340b7d8e318d0017638c634113d8e318d0067638c634113d80718d02df601c634159d80038d0000000006010538000180017601c634019d80718d0
noncomputable def c102tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2ab201c69b40028e31a6d00011a3b284002c68eba900111a3a6c4000468e615520a000e8740000003281067718c6340aa4000028100011a38a040550e8eca1
noncomputable def c102tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789676497104) c102tll c102tlr
noncomputable def c102trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x22638d36e805b8e34dba000a0001438aac8074dba000a38d36e805bc631a6d003318c69b4002c631a6d016e38c69b400c8e31a6d022718c69b54828000382
noncomputable def c102trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15438d1d9c0004634767000118d1c5c004463474f000b18d1d7c05500004030001473100c05bc634dba000b18d36e8089c634dba003318d36e8aa40074717
noncomputable def c102tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3370339770) c102trl c102trr
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36924758637) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x46341c6801d23188e3100e31a380018000), (unpackWindows 10 3 5 0xaac8019016e044c05515480010a4140028000), c102t⟩
theorem c102tll_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tll.values = true := by
  decide +kernel
theorem c102tlr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tlr.values = true := by
  decide +kernel
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789676497104) c102tll c102tlr (by decide +kernel) c102tll_closed c102tlr_closed
theorem c102trl_closed : every (GhostNGram.checkLocal c102M c102S 2) c102trl.values = true := by
  decide +kernel
theorem c102trr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102trr.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 2) c102tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3370339770) c102trl c102trr (by decide +kernel) c102trl_closed c102trr_closed
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 2) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36924758637) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 10382637217
noncomputable def c103tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2d160e9da65b46c3a763440560e9da658b3400022a58828003a1d66a2000e87405b0e9d8d10000000ca062cc8074eb82b100000a0751380001800000000060105380001802b3201d3ae22c9000050d
noncomputable def c103tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb458002b52ed1600039538da34ed2ccc002d3b4b332da34ed2cce2cd00747470158000100cb6880746768da201d19d80560e8eca266a20000e08002800060eb4583a3b3a8ac40074717
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1684298269570) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1d3a01d00018000), (unpackWindows 12 3 5 0x8b3568d805b33518da25b46d1600ac2b10c4140028000), c103t⟩
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tl.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 2) c103tr.values = true := by
  decide +kernel
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 2) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1684298269570) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 14222637217
noncomputable def c104tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c70031003c430f0000c330303c0c330f0
noncomputable def c104tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f3730cd00f34c0cd00fc703f130fc430cd
noncomputable def c104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c104tll c104tlr
noncomputable def c104trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0cc0030cc0c30ce0c0c8300ecc03b30ce
noncomputable def c104trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cfc033fc0cff3f03c3c0ccf030fc0cc03f
noncomputable def c104tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3843) c104trl c104trr
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c104t⟩
theorem c104tll_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tll.values = true := by
  decide +kernel
theorem c104tlr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tlr.values = true := by
  decide +kernel
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c104tll c104tlr (by decide +kernel) c104tll_closed c104tlr_closed
theorem c104trl_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trl.values = true := by
  decide +kernel
theorem c104trr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104trr.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 2) c104tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3843) c104trl c104trr (by decide +kernel) c104trl_closed c104trr_closed
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 2) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 15502637217
noncomputable def c105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334cf1f3c40f100c3c3000c70f1
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cff00330c8c0ef03833f
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c105t⟩
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 18062637217
noncomputable def c106t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333f330c33fc00cc323038c03c0340f1c3c403100c3c30c0c4ccd
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c106t⟩
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  decide +kernel
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 20622637217
noncomputable def c107tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3c30031333c03cf0cf3c0f0f0033c030f0000c0f030cc3c30cf0
noncomputable def c107tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3433cdcc33403cdc0f3433f1ccfc703f1c03c403f130fc430cd
noncomputable def c107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c107tll c107tlr
noncomputable def c107trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c0ccf033f338c00303c0cf0ce0f33830ce0c0c8300ecc33b3cce
noncomputable def c107trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf3ff3cffc33f03cff0f3f00cff033fcfc0cc03ff00fcc33f
noncomputable def c107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16131) c107trl c107trr
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 6 3 2 0x3f30ccc00), c107t⟩
theorem c107tll_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tll.values = true := by
  decide +kernel
theorem c107tlr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tlr.values = true := by
  decide +kernel
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c107tll c107tlr (by decide +kernel) c107tll_closed c107tlr_closed
theorem c107trl_closed : every (GhostNGram.checkLocal c107M c107S 2) c107trl.values = true := by
  decide +kernel
theorem c107trr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107trr.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 2) c107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16131) c107trl c107trr (by decide +kernel) c107trl_closed c107trr_closed
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 2) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 21902637217
noncomputable def c108tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cdff3c7000dcf3c7ccf10f3c4fcf1c33c700f1033c70031000c0f030003c4ccf1
noncomputable def c108tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cffc33f00cfcc0c3f030f033f3000cf30efcc38330e0c0c8300eccc3bc003
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c108t⟩
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tl.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 2) c108tr.values = true := by
  decide +kernel
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 2) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 24462677217
noncomputable def c109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c8c0e33f43fdcff70f103f403100c3c3003c70fd
noncomputable def c109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ff3fff0ff33fc3ff30ffc3f0f0f3c33f0c0ff
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c109t⟩
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  decide +kernel
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 142693237
noncomputable def c110t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ec00ccfd03c70f130c83cccf3000c00c3c300330031
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c110t⟩
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  decide +kernel
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 142693437
noncomputable def c111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff03fccff0cfc00c3c30f0f3cfc
noncomputable def c111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cc323038cfd00c40f1c3c7cfd
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c111t⟩
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tl.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tr.values = true := by
  decide +kernel
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 142693457
noncomputable def c112t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec00f0f133f4c32cff003100c3c300ff00f1
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c112t⟩
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  decide +kernel
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 2702701217
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f403d3fc7ff103f70f10fc403100c3c3003c73f1
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f0033f3bfcec03cc0e333bffdcff4ffd30cbcce
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 3982701217
noncomputable def c114tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc403100c0c30f0c00f1
noncomputable def c114tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff7cfd03f70fd33f43fd
noncomputable def c114tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c114tll c114tlr
noncomputable def c114trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3bcce0f380ce30c800e3038cce
noncomputable def c114trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f00f000f003003c0cf
noncomputable def c114tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c114trl c114trr
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c114t⟩
theorem c114tll_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tll.values = true := by
  decide +kernel
theorem c114tlr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tlr.values = true := by
  decide +kernel
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c114tll c114tlr (by decide +kernel) c114tll_closed c114tlr_closed
theorem c114trl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114trl.values = true := by
  decide +kernel
theorem c114trr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114trr.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c114trl c114trr (by decide +kernel) c114trl_closed c114trr_closed
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 5262701217
noncomputable def c115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff4ffdf3f7ff133f43fdcfc70f10fc403100c3c3003c4ff1
noncomputable def c115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf033c00fc03f0cf000cfceff38cce30c8c0ef33b003
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c115t⟩
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tl.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 1) c115tr.values = true := by
  decide +kernel
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 1) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 7822701217
noncomputable def c116tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b2f2bc02a900000a04002de4cbc001737932f00aad8072bc0000b2632f000028e4cbc0000000006010538000180000ac632f0005c8e4cbc0
noncomputable def c116tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x550eafda1000b2bbf2a400049977950001795de554828003a9d0000cbbde54aa40075795000177bca0400032ef28100012bbca040003197795
noncomputable def c116tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c116tll c116tlr
noncomputable def c116trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2de5783e0173795e0f8002c99783e000a395e0f805c8e5783e000acbbe0f8aad807583e0154395dfb54828000382000a0001438002b19783e
noncomputable def c116trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5832f265f2e60cbc997c0585e4c65f016001c997cb98007265f0160c63197c058498c65f0160c65e4fc058499793f56e0000e55c0580e4c65f
noncomputable def c116tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014787) c116trl c116trr
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 748255205) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2f2b8e57932ec65c03ab2f200e4cbbef260e4c9318c6300018000), (unpackWindows 7 3 5 0x556c05c80aa2a90a4140028000), c116t⟩
theorem c116tll_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tll.values = true := by
  decide +kernel
theorem c116tlr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tlr.values = true := by
  decide +kernel
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c116tll c116tlr (by decide +kernel) c116tll_closed c116tlr_closed
theorem c116trl_closed : every (GhostNGram.checkLocal c116M c116S 2) c116trl.values = true := by
  decide +kernel
theorem c116trr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116trr.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014787) c116trl c116trr (by decide +kernel) c116trl_closed c116trr_closed
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 2) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 748255205) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 10382701217
noncomputable def c117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fdf3f43fdffc73f13fc4cfdc3c403103c7cf000c3c30ffc03f1
noncomputable def c117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc00cfceff3b00f333bf32303bc32fff4c323ccbcce
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c117t⟩
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tl.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 1) c117tr.values = true := by
  decide +kernel
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 1) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 11662701217
noncomputable def c118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffd0ff73fd33f4ff1ffc7cfd0fc40f1c3c403100c3c30c0c73f1
noncomputable def c118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cffc0fc033c0f00fc00cfceff38cce30c8c0ef338c03
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c118t⟩
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  decide +kernel
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 15502701217
noncomputable def c119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdc3f4cfd30f4ff1ffc40fd0fc40f1c3c403100c3c3030c73f1
noncomputable def c119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc00cfceff3b03f333bc32303bffdcff4ffd30cbcce
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c119t⟩
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  decide +kernel
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 16782701217
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd3fc7ff133f70f10fc403100c3c3003c73f1
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffff3b003c0fcccef338c323ff7ffd3038fce
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 1) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 18062701217
noncomputable def c121tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc703100c3c3000c40f1
noncomputable def c121tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ffdfff43fdffc4cfdf3f73fd
noncomputable def c121tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c121tll c121tlr
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3ffccfff0ff0fff3ff03f300fc03ff38ccef338fcec00cc3f
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c121t⟩
theorem c121tll_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tll.values = true := by
  decide +kernel
theorem c121tlr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tlr.values = true := by
  decide +kernel
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c121tll c121tlr (by decide +kernel) c121tll_closed c121tlr_closed
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 1) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 20622701217
noncomputable def c122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc4cfdcfc70f10fc4ff100c4ff0ffc0cf000c3c30f3c00f1
noncomputable def c122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc00cfceff3b03f3338c323038ffd0ff73fdfff7cce
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c122t⟩
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tl.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 1) c122tr.values = true := by
  decide +kernel
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 21902701217
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdffc73f13fc4cfdf3c70f133c403100c3c3003c43f1
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff0033f3bfcec0ffc0e3338c323ff7ffd303bcce
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 1) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 1) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 24462701217
noncomputable def c124tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4cf1f3c40f100c3c3000c70f1
noncomputable def c124tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff7cfd0ff70fd3fc7ff1c0f4cfd
noncomputable def c124tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c124tll c124tlr
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fcfc3330fcc3ff0ffcef338fcef03bffd30c8c0e333b003
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c124t⟩
theorem c124tll_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tll.values = true := by
  decide +kernel
theorem c124tlr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tlr.values = true := by
  decide +kernel
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c124tll c124tlr (by decide +kernel) c124tll_closed c124tlr_closed
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 3982709217
noncomputable def c125t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00c0cfcf38c0e0f3800330cb0f133f403100c3c3003c400e
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c125t⟩
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  decide +kernel
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 5262709217
noncomputable def c126t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf000c3cecf3b00330cb0f133f403100c3c3003c4c0e
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c126t⟩
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  decide +kernel
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 11662709217
noncomputable def c127t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0c0cfc00c3cecf3830330cb0f133f403100c3c3003c4c0e
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c127t⟩
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  decide +kernel
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 15502709217
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0c8c3d33f7cfd30c40f100c3c3000c70f1
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff00300fc0ffcf38fce033b0ce0f3bfce
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 16782709217
noncomputable def c129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00c0ff30383cecf3b0f133f403100c3c3003c4c32
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c129t⟩
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  decide +kernel
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 18062709217
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4cfdf3f703100c3c3000c40f1
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff00cc3f03fffce0f3b3ce3f3b003
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 21902709217
noncomputable def c131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f4ff10fc73f1ffc70f133c403100c3c3003c7cf1
noncomputable def c131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffff3b003c0fc3cecf38cce303bc0ef338fce
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c131t⟩
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  decide +kernel
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 3982717217
noncomputable def c132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80fdc3f4cfd00c40f100c0c30f0c30f1
noncomputable def c132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf3f0c00f0f3c3c330380cec00f3c3
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c132t⟩
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tl.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tr.values = true := by
  decide +kernel
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 5262717217
noncomputable def c133t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf003c003c00c0cf30cb0f133f403100c3c3003c4c0e
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c133t⟩
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  decide +kernel
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 7822717217
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9aac000def5482800389d000b16566a4aa40000281000000006010538000180015438b2a800000003281
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2cd401bed8cb350071c332cd401bed6c0550000403520a0000e08002800050e016638b1558aa40071617
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2657511028677) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe238b00018000), (unpackWindows 7 3 5 0x2ccb3500aa2a90a4140028000), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 2) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2657511028677) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 10382717217
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfd0ff40fd03c70f1c3f4ff0ffc0cf000c3c30f3c0031
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf0f0f3c33f0cf3230383323ff4c32cccb003
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 1) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 11662717217
noncomputable def c136tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3230383f1cfc4cfdc0c40f100c3c3000c70f1
noncomputable def c136tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fc33c3cf0c0f3033f3b003300cf03
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c136t⟩
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tl.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tr.values = true := by
  decide +kernel
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 16782717217
noncomputable def c137t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcfff0033038ccec0ff0f133f403100c3c3003c4c32
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c137t⟩
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 1) c137t.values = true := by
  decide +kernel
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 18062717217
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4cfdf3f703100c3c3000c40f1
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccffc00fc03f0ffcff
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 20622717217
noncomputable def c139tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30031003c73ff033fc03ff03ffc0f3f003fc033f0000c0f030ccfc30ff0
noncomputable def c139tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff70ffd00ff703fd30ff73ff10c3f4cff103fc70ff10ffc730fd
noncomputable def c139tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c139tll c139tlr
noncomputable def c139trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc3c3f0cffce0ff3b3fce3000c33ceccf3830320fff73ffd0c038f3ce
noncomputable def c139trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33fffcffff0ffc0fffc3ffc03ffc0ffcc0ff0ff0f3fc3f03fcc3ff
noncomputable def c139tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53187) c139trl c139trr
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c139t⟩
theorem c139tll_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tll.values = true := by
  decide +kernel
theorem c139tlr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tlr.values = true := by
  decide +kernel
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c139tll c139tlr (by decide +kernel) c139tll_closed c139tlr_closed
theorem c139trl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139trl.values = true := by
  decide +kernel
theorem c139trr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139trr.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53187) c139trl c139trr (by decide +kernel) c139trl_closed c139trr_closed
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 2) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 21902717217
noncomputable def c140tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f133c7cf10fc40f100c3c3000c70f1
noncomputable def c140tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff43fdcff4cfdffc40fdc3f7cfd
noncomputable def c140tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c140tll c140tlr
noncomputable def c140trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3bfcec00ccce30c8c0ef03bcce
noncomputable def c140trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff0ff3f0ffc3c0fc3ff
noncomputable def c140tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13251) c140trl c140trr
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c140t⟩
theorem c140tll_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tll.values = true := by
  decide +kernel
theorem c140tlr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tlr.values = true := by
  decide +kernel
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c140tll c140tlr (by decide +kernel) c140tll_closed c140tlr_closed
theorem c140trl_closed : every (GhostNGram.checkLocal c140M c140S 1) c140trl.values = true := by
  decide +kernel
theorem c140trr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140trr.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 1) c140tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13251) c140trl c140trr (by decide +kernel) c140trl_closed c140trr_closed
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 1) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 143413257
noncomputable def c141t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03b00330cbcf10034c0ec3c403103c40cc00c3030c330cf1
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c141t⟩
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 1) c141t.values = true := by
  decide +kernel
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 3983365297
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f103330cc00c00f0c3c0031
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff33b003003cc0effc403230c8cce
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 1) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 1) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 7823365297
noncomputable def c143t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00c00f303bcf130cbc0ec3c403103c40cc00c3030c330cf1
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c143t⟩
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 1) c143t.values = true := by
  decide +kernel
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 10383365297
noncomputable def c144tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x328101540836e80002c21574c2a900000a04000420d71400000000600000420d1802a90001dc500004215714
noncomputable def c144tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x59c210aaa000a0842aa80598210aaa000b0842aa8002820d50e000b06de6a54828000382000a0001438002c20d50e
noncomputable def c144tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68825729) c144tll c144tlr
noncomputable def c144trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550210837521c000207c05500108372cd400420dc059c20d55e00010841ae8002c2106ba016608355780550000403
noncomputable def c144trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15d084215c0570210857001d084215c0074210837001c08420dc05542108372cd508420dc0070210857
noncomputable def c144tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770143488055) c144trl c144trr
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731218249402) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x21080210002108341068000), (unpackWindows 5 3 5 0xb3015455200028000), c144t⟩
theorem c144tll_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tll.values = true := by
  decide +kernel
theorem c144tlr_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tlr.values = true := by
  decide +kernel
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68825729) c144tll c144tlr (by decide +kernel) c144tll_closed c144tlr_closed
theorem c144trl_closed : every (GhostNGram.checkLocal c144M c144S 2) c144trl.values = true := by
  decide +kernel
theorem c144trr_closed : every (GhostNGram.checkLocal c144M c144S 2) c144trr.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770143488055) c144trl c144trr (by decide +kernel) c144trl_closed c144trr_closed
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 2) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731218249402) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 23183365297
noncomputable def c145tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281015408b6e80002c63574c2a900000a04000462d71400000000600000462d1802a90001dc500004635714
noncomputable def c145tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x59c631aaa000a08c6aa80598231aaa000b18c6aa8002822d50e000b16de6a54828000382000a0001438002c62d50e
noncomputable def c145tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73020033) c145tll c145tlr
noncomputable def c145trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5502318b7521c000227c05500118b72cd400462dc059c62d55e000118c5ae8002c6316ba016608b55780550000403
noncomputable def c145trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15d18c635c05702318d7001d18c635c00746318b7001c08c62dc05546318b72cd518c62dc00702318d7
noncomputable def c145tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 770143623351) c145trl c145trr
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731218253498) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x23188231002318b41168000), (unpackWindows 5 3 5 0xb3015455200028000), c145t⟩
theorem c145tll_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tll.values = true := by
  decide +kernel
theorem c145tlr_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tlr.values = true := by
  decide +kernel
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73020033) c145tll c145tlr (by decide +kernel) c145tll_closed c145tlr_closed
theorem c145trl_closed : every (GhostNGram.checkLocal c145M c145S 2) c145trl.values = true := by
  decide +kernel
theorem c145trr_closed : every (GhostNGram.checkLocal c145M c145S 2) c145trr.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 770143623351) c145trl c145trr (by decide +kernel) c145trl_closed c145trr_closed
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 2) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731218253498) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 143373337
noncomputable def c146tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c7ccf1033c400f1c03c70cf1c0333c330003330330000c0033030cc30031
noncomputable def c146tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0c3f030ff30eccc38f30e3000c30320c03bfcf1cf3c4fcf1c0034330e
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c146t⟩
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tl.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tr.values = true := by
  decide +kernel
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 2) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 143381337
noncomputable def c147tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33c4ccf1c03c70031003c40cf1c0333c330003330330000c0033030cc00031
noncomputable def c147tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3030fc0c3fcc3b330e3cc38c0030c03b000d0c0c8fcf10f3c73cf1ff3c4330e
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249073) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c147t⟩
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tl.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tr.values = true := by
  decide +kernel
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 2) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249073) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 143397337
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf1c33c4ccf1c03c70031003c40cf1c0333c330003330330000c0033030cc00031
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3030fc0c30000cf30efcc38c0030cc3830320c03bfcf1cf3c4fcf1c0037330e
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 2) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 143413337
noncomputable def c149tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cc30cc3c330003300330000c0c030f00c30330
noncomputable def c149tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33c7f0f1033c730f1003c700f10c3c4f0f1
noncomputable def c149tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c149tll c149tlr
noncomputable def c149trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00ec003430320c038fcf1f33c43cf1cf3c7fcf1
noncomputable def c149trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf030fc0033030ff30e0cc3b330e3cc38c003
noncomputable def c149tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c149trl c149trr
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c149t⟩
theorem c149tll_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tll.values = true := by
  decide +kernel
theorem c149tlr_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tlr.values = true := by
  decide +kernel
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c149tll c149tlr (by decide +kernel) c149tll_closed c149tlr_closed
theorem c149trl_closed : every (GhostNGram.checkLocal c149M c149S 2) c149trl.values = true := by
  decide +kernel
theorem c149trr_closed : every (GhostNGram.checkLocal c149M c149S 2) c149trr.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c149trl c149trr (by decide +kernel) c149trl_closed c149trr_closed
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 2) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 143421337
noncomputable def c150tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb79baea00550013774000a09baea005c826eba8000b09baea00005e137140000ebcdc500005e6e18000000000600000426e1802a90001dc5005500eeda0
noncomputable def c150tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32a60000a1d000a776f2a40003af02810000ebc20540004dd78150000000ca040004dc32810155784ddd00553af37742a900000a040005e10281
noncomputable def c150tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 795911206772) c150tll c150tlr
noncomputable def c150trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb09b9438002de6e50e520a0000e08002800050e000a09b9438aa63af0a4d2a99375e9340553af4eb12e540053ac40555e14eb12a980002934002cdd7865
noncomputable def c150trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x555e1363b0154ebcd8ec05500004032e54001d8ec055001363b2abaebc2748aaecdd79d2000b375e708aae80009d2caba000274805c80ee56e
noncomputable def c150tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732891586) c150trl c150trr
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817099441) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1375dd79de130026ebc2f37426e04dc03b80038000), (unpackWindows 6 3 5 0x5c972a015455200028000), c150t⟩
theorem c150tll_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tll.values = true := by
  decide +kernel
theorem c150tlr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tlr.values = true := by
  decide +kernel
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 795911206772) c150tll c150tlr (by decide +kernel) c150tll_closed c150tlr_closed
theorem c150trl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150trl.values = true := by
  decide +kernel
theorem c150trr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150trr.values = true := by
  decide +kernel
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732891586) c150trl c150trr (by decide +kernel) c150trl_closed c150trr_closed
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 2) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817099441) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 143437337
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c7ccf1033c400f1c03c70cf1c0333c330003330330000c0033030cc30031
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3030fc0c33000cf30efcc3bc0030cc3830320c03bfcf1cf3c4fcf1c0037330e
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 2) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 143453337
noncomputable def c152tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc0033033030cc3c330f00c03030000c30030300c00330
noncomputable def c152tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f1fc3c7c0f10c3c730f1003c700f10033300ccc00c4c0f1
noncomputable def c152tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c152tll c152tlr
noncomputable def c152trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300fd0c0cbfcf1c00f400fd0f3c73cf1c33c4ccf1f33c4fcf1
noncomputable def c152trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0c3f030ff30e3000fc0030cc3b330ecc038f00efc038f30e
noncomputable def c152tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c152trl c152trr
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c152t⟩
theorem c152tll_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tll.values = true := by
  decide +kernel
theorem c152tlr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tlr.values = true := by
  decide +kernel
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c152tll c152tlr (by decide +kernel) c152tll_closed c152tlr_closed
theorem c152trl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trl.values = true := by
  decide +kernel
theorem c152trr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152trr.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c152trl c152trr (by decide +kernel) c152trl_closed c152trr_closed
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 2) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c153M : Machine 4 := unpackMachine4 143461337
noncomputable def c153tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x33951e12db8736c03c3680b951e12db86e54784b6e14ea800781400000000600aa400078146d90001e05005500f0da0
noncomputable def c153tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb9cc25bca9000a786f2a405cc25bca97373096f2a400000032812a900000a05b64000028153aa0000a072a70000a9d
noncomputable def c153tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3480803543380) c153tll c153tlr
noncomputable def c153trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5c80f056e754a0000e08002800050e539a0002c794828000382ce73096f2a72a700076c1539a786f366c828000382
noncomputable def c153trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xce5403c1d2cb9500077436e54001dd0c05500004032e7278495b9b9c9e1256ece7278495b9cdb0000403
noncomputable def c153tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1983336351086) c153trl c153trr
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1897505602729) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3c2403c00038000), (unpackWindows 17 3 5 0x67396e725ce5cdc80b9736ca7572a729cdce54dca8b9500aa6d9055200028000), c153t⟩
theorem c153tll_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tll.values = true := by
  decide +kernel
theorem c153tlr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tlr.values = true := by
  decide +kernel
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3480803543380) c153tll c153tlr (by decide +kernel) c153tll_closed c153tlr_closed
theorem c153trl_closed : every (GhostNGram.checkLocal c153M c153S 2) c153trl.values = true := by
  decide +kernel
theorem c153trr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153trr.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1983336351086) c153trl c153trr (by decide +kernel) c153trl_closed c153trr_closed
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 2) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1897505602729) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 143469337
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c7ccf1033c400f1c03c70cf1c0333c330003330330000c0033030cc30031
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0c3f030ff30eccc38f30e3000c30320c03bfcf1cf3c4fcf1c00f4330e
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 2) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 143501337
noncomputable def c155tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccf1033c70cf1303c400f1c03c7c0f1c0333c330003330330000c0033030cc30031
noncomputable def c155tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0c33000cc0c33cc38330eccc3bf30e0c03b003d0c0c8fcf10f3c73cf1ff3c7300e
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249073) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c155t⟩
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tl.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tr.values = true := by
  decide +kernel
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 2) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249073) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 143517337
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c7ccf1033c400f1c03c70cf1c0333c330003330330000c0033030cc30031
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0c3f030ff30eccc38f30e3000c30320c03bfcf1cf3c4fcf1c00f4330e
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 2) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 143437357
noncomputable def c157tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcc30f300fccc3f3003cc000c000ccc033303cc
noncomputable def c157tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc70f3133cc4c331c00c40331c0cc40f31
noncomputable def c157tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c157tll c157tlr
noncomputable def c157trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfcb30f20cfc83032c03c40f0dc3c3430f2
noncomputable def c157trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3300c0c03c300c300e0ffcb3ff23ffc8c003
noncomputable def c157tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c157trl c157trr
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xccc00), c157t⟩
theorem c157tll_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tll.values = true := by
  decide +kernel
theorem c157tlr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tlr.values = true := by
  decide +kernel
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c157tll c157tlr (by decide +kernel) c157tll_closed c157tlr_closed
theorem c157trl_closed : every (GhostNGram.checkLocal c157M c157S 2) c157trl.values = true := by
  decide +kernel
theorem c157trr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157trr.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 2) c157tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c157trl c157trr (by decide +kernel) c157trl_closed c157trr_closed
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 2) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 143517357
noncomputable def c158tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcc30f300fccc3f3003cc000c000ccc033303cc
noncomputable def c158tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc70f3133cc4c331c00c40331c0cc40f31
noncomputable def c158tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c158tll c158tlr
noncomputable def c158trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccfcb30f20cfc83032c03c40f3dc3cf430f2
noncomputable def c158trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3330c0cc3c330c300e0ffcb3ff23ffc8c003
noncomputable def c158tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c158trl c158trr
noncomputable def c158t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c158tl c158tr
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xccc00), c158t⟩
theorem c158tll_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tll.values = true := by
  decide +kernel
theorem c158tlr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tlr.values = true := by
  decide +kernel
theorem c158tl_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c158tll c158tlr (by decide +kernel) c158tll_closed c158tlr_closed
theorem c158trl_closed : every (GhostNGram.checkLocal c158M c158S 2) c158trl.values = true := by
  decide +kernel
theorem c158trr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158trr.values = true := by
  decide +kernel
theorem c158tr_closed : every (GhostNGram.checkLocal c158M c158S 2) c158tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c158trl c158trr (by decide +kernel) c158trl_closed c158trr_closed
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 2) c158t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c158tl c158tr (by decide +kernel) c158tl_closed c158tr_closed
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 143381377
noncomputable def c159tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x24aa437993d92a8001df05f6400002810000000ca040004379915000a786f2c15479e1bcd800000000600ac400078147d90001e050ac40000281
noncomputable def c159tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x560000403a3ec000100d5478000b1e015803c368a8fb00f0da2620a0000e0ac8280003825524786d59412500f0a6da49403c29b4002800060e
noncomputable def c159t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2447488357) c159tl c159tr
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3c3603c00038000), (unpackWindows 12 3 5 0xa3ed25515490012551e02b2925024a7d9056200028000), c159t⟩
theorem c159tl_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tl.values = true := by
  decide +kernel
theorem c159tr_closed : every (GhostNGram.checkLocal c159M c159S 2) c159tr.values = true := by
  decide +kernel
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 2) c159t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2447488357) c159tl c159tr (by decide +kernel) c159tl_closed c159tr_closed
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 143413377
noncomputable def c160tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1d74c1d059f503143c74216d81d74c85b49f5075d31084a7d40574c85b49f5015d3074167d4000051d085b3000531084a7d4053080001d0140000000000c00000085b483003d82000074050574c42129f50
noncomputable def c160tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x15d4167dd3115d75059f74c4575d6d27dd3175d76129f74c4015d6d27dd3175d75b49f74c4000584a7dd3100576129f74c400006d20c5013d8200000140400000000c50100001085b4854575d84a7dd31
noncomputable def c160tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 91293824845057) c160tll c160tlr
noncomputable def c160trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x143d80074212200575084a31f8c50f0000181e0001400003038000585b48c0e0053001d08489d314007416853081400001c0853141d084a6d74c51085b48f5d3140001cf4174c50742129b5820500000702
noncomputable def c160trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x75d31085b512dd74c0074145b15d30742150add74c1d08542b00531085b512dd75d1d058c7e005300000200dd75d85b48c7e75d75084a31f8575d85b48c7e15d74741631f943d800000803
noncomputable def c160tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 96058052086910) c160trl c160trr
noncomputable def c160t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 518270505966897) c160tl c160tr
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x1d085085b1d05a16d200741084a0001c0000), (unpackWindows 13 3 6 0x1d75d15d74015d50f61d3143143dd74c15d30014c3d8205308000140000), c160t⟩
theorem c160tll_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tll.values = true := by
  decide +kernel
theorem c160tlr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tlr.values = true := by
  decide +kernel
theorem c160tl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 91293824845057) c160tll c160tlr (by decide +kernel) c160tll_closed c160tlr_closed
theorem c160trl_closed : every (GhostNGram.checkLocal c160M c160S 2) c160trl.values = true := by
  decide +kernel
theorem c160trr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160trr.values = true := by
  decide +kernel
theorem c160tr_closed : every (GhostNGram.checkLocal c160M c160S 2) c160tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 96058052086910) c160trl c160trr (by decide +kernel) c160trl_closed c160trr_closed
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 2) c160t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 518270505966897) c160tl c160tr (by decide +kernel) c160tl_closed c160tr_closed
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 143461377
noncomputable def c161tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26bac3799bd9aea001df05f6400002810000000ca040004379995000a786f2c17579e1bcd800000000600ac400078147d90001e050ac40000281
noncomputable def c161tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x560000403abec000100d7578000b1e015803c368aafb00f0da2620a0000e0ac8280003825d66786d79413580f0aedacd603c2bb4002800060e
noncomputable def c161t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2581706213) c161tl c161tr
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3c3603c00038000), (unpackWindows 12 3 5 0xabed35d575980135d5e02b2b35826b7d9056200028000), c161t⟩
theorem c161tl_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tl.values = true := by
  decide +kernel
theorem c161tr_closed : every (GhostNGram.checkLocal c161M c161S 2) c161tr.values = true := by
  decide +kernel
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 2) c161t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2581706213) c161tl c161tr (by decide +kernel) c161tl_closed c161tr_closed
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 143517377
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5671b5b000159bd00c0005671b23015403b2a894828000382000a000143805500004030010cace2f400000032810000cacde540029d959a800000000600aa400076142a900000a0400b32b38c5
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1d95656603b00038000), (unpackWindows 4 3 5 0x15455200028000), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 2) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 143365397
noncomputable def c163t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0cf03303b0030c0c0f1c3c70cc00c00cc00c4c32
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c163t⟩
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 1) c163t.values = true := by
  decide +kernel
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 143413437
noncomputable def c164tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x36cb00707cc2ed8002bb619678003ac001583ac3a818878003ac02b1001c1f336cb000799462260003272d3c80001800000000060113c80001802b10001e6519698000c9c
noncomputable def c164tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdef605776c405d8d5ddb1db2c000143405d815ddb12ef605776c4ac40000281db2c0000a04bb60eb0ed82ed801abb637b6006aed8ded83ac3b600000003281
noncomputable def c164tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3828426518232) c164tll c164tlr
noncomputable def c164trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x620a0000e099628000382db2c000d555889800386565a6000e1977bdd61ddb12b1001d60f405dd61ddb1def635776c4002d61ddb12ef758776c76cb007583d
noncomputable def c164trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2ed801d6d0f7b60075b430158000100f7b60000b2bded8000ecac05d8eb06762ef63ac19d8bbd806a6762ef600299db7bd800a676def601a99db7bd8eb0676
noncomputable def c164tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090190) c164trl c164trr
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 806796778929) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3a8eb000d400280018000), (unpackWindows 12 3 5 0xdef65dec05ded9665a6c44f7b6176c015856200028000), c164t⟩
theorem c164tll_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tll.values = true := by
  decide +kernel
theorem c164tlr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tlr.values = true := by
  decide +kernel
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3828426518232) c164tll c164tlr (by decide +kernel) c164tll_closed c164tlr_closed
theorem c164trl_closed : every (GhostNGram.checkLocal c164M c164S 2) c164trl.values = true := by
  decide +kernel
theorem c164trr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164trr.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 2) c164tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090190) c164trl c164trr (by decide +kernel) c164trl_closed c164trr_closed
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 2) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 806796778929) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 143493437
noncomputable def c165tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0cfcf3f03fcf0f00fc00c3c3030f30fc
noncomputable def c165tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003f3f4c32303b0f1fff003103c4cfd
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c165t⟩
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tl.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 1) c165tr.values = true := by
  decide +kernel
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 1) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 23183365497
noncomputable def c166tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x520a0000e08002800050e00019a8ca04aa400002810000000ca04002e6b79a901540cd6e80000663579400011cd5e5000067351800000000060000047351802a90001de50002e6357cc
noncomputable def c166tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4739ab22a9000458f80006639ab201679cc6aa8aa40019ab2000b98e6ac8002c731aaa01671cc6aa80028331aaa000b1cd5438002e73550e01660cc6aa8002e731aaa
noncomputable def c166tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 674452750) c166tll c166tlr
noncomputable def c166trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x199cc731c0566731cc700191cc731c0060331cc701580cc731c0564731cc7521e000227c059e73555e0154000100c059833555e000b98c58f8000473163e01671cd55794860000cc7
noncomputable def c166trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5547398d72cd51ce635cb3566398d72cd4006635c05566398d7001f98e635c007e7318d7015f9cc635c007c7318d7001e0cc635c05783318d7015f1cc635c05500198d7
noncomputable def c166tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1717804231) c166trl c166trr
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107157054) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x239ce63900339cd639a8335ce631cc41988000), (unpackWindows 5 3 5 0xb3015455200028000), c166t⟩
theorem c166tll_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tll.values = true := by
  decide +kernel
theorem c166tlr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tlr.values = true := by
  decide +kernel
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 674452750) c166tll c166tlr (by decide +kernel) c166tll_closed c166tlr_closed
theorem c166trl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166trl.values = true := by
  decide +kernel
theorem c166trr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166trr.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1717804231) c166trl c166trr (by decide +kernel) c166trl_closed c166trr_closed
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 2) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107157054) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 1423365537
noncomputable def c167tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c3f0f0fc3003cf03c003f0000c30030303c303f0
noncomputable def c167tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f10cfc733f13cfc4c0f1c00c400f1c03c7c0f1
noncomputable def c167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196860) c167tll c167tlr
noncomputable def c167trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc03bfff10c0c8300e0ffc73ff1c3fc4cff1f3fc4fff1
noncomputable def c167trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0cf3000fc00f3033cf3cefc33833ceccf3bf3ce
noncomputable def c167tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c167trl c167trr
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c167t⟩
theorem c167tll_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tll.values = true := by
  decide +kernel
theorem c167tlr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tlr.values = true := by
  decide +kernel
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196860) c167tll c167tlr (by decide +kernel) c167tll_closed c167tlr_closed
theorem c167trl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167trl.values = true := by
  decide +kernel
theorem c167trr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167trr.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c167trl c167trr (by decide +kernel) c167trl_closed c167trr_closed
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 2) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 3983365537
noncomputable def c168tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cff1c3fc4cff1c03c70031003c40ff1c03f3c3f0003f303f0000c003f030fc00031
noncomputable def c168tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033fc0cf0000cf3cefcf38c0030cf3b000e0c03bfff1cffc4fff10c0cb33ce
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c168t⟩
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tl.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tr.values = true := by
  decide +kernel
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 2) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 5263365537
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cff1c3fc4cff1c03c70031003c40ff1c03f3c3f0003f303f0000c003f030fc00031
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033fc0cf3000ff3ce0000f000fccf38300e0cf3bfff1cffc4fff10c0c8f3ce
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 2) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 9103365537
noncomputable def c170tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa7abdf100003eaf794015403be680aa40007794000000006000003def180000157bc60000055ef794
noncomputable def c170tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb57b22a405880ec8a9000af7b22a40000003281000af7d5f10002d5f57c42a900000a040003de3281
noncomputable def c170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23757543364) c170tll c170tlr
noncomputable def c170tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x154fabd8fc05555ef63f01547abd8fcb15000763f016203bd53805500004030154f7bd8fc0589eafab20162f7beac8058d5efab2000b57bd4394828000382000a0001438002bdef50e2c62001eac8058beafab2
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 702494889) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2afabdf501eafabcf57d5ef7bde03bc0038000), (unpackWindows 5 3 5 0xb1015455200028000), c170t⟩
theorem c170tll_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tll.values = true := by
  decide +kernel
theorem c170tlr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tlr.values = true := by
  decide +kernel
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23757543364) c170tll c170tlr (by decide +kernel) c170tll_closed c170tlr_closed
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tr.values = true := by
  decide +kernel
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 2) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 702494889) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 10383365537
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1378ca040029df58a90000000ca040029d937c42a900000a040003de32810001364de50000326f7940000f64de50000326f180000000006000004def1802a90001de5005500efaa0
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x553d9363f0155364d8fc055326f63f0154000100cb15000763f0154764d8fc002cdec9aa000ac9b26a8002b26f50e000a0001438002cdef50e016203b26a805880ef556
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1409420362626) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1364dec99d9364df37bc077b26c9bd803b00038000), (unpackWindows 5 3 5 0xb1015455200028000), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 2) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1409420362626) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 11663365537
noncomputable def c172tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00c400fcc03f0c3f0000c003f0c0fc3c3f0
noncomputable def c172tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc4cff1f3fc40ff1c03c4c0f1f03c70ff1
noncomputable def c172tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c172tll c172tlr
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf033ff3033033f33033000c33033cc0cf3ce0cf3b33ce0c038fff1fffc43032cc03bf3ce
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c172t⟩
theorem c172tll_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tll.values = true := by
  decide +kernel
theorem c172tlr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tlr.values = true := by
  decide +kernel
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c172tll c172tlr (by decide +kernel) c172tll_closed c172tlr_closed
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 2) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 16783365537
noncomputable def c173tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33fc7cff103fc400f1c03c70ff1c03f3c3f0003f303f0000c003f030fc30031
noncomputable def c173tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fff03fff3ceccf38f3ce3000c300ecc03bfff1cffc4fff10c0c833ce
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c173t⟩
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tl.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tr.values = true := by
  decide +kernel
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 2) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 21903365537
noncomputable def c174tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1003f300fcc00c4c3f0000c003f0c0fc3c3f0
noncomputable def c174tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff1fcfc40ff1c3fc733f13c3c7f0f10cfc4f3f1
noncomputable def c174tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c174tll c174tlr
noncomputable def c174trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ce0c03bf00e3c33bfff10ffc73ff13ffc43032
noncomputable def c174trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03ffc03f303fcc003ccf38f3cefcf3bc003
noncomputable def c174tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c174trl c174trr
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c174t⟩
theorem c174tll_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tll.values = true := by
  decide +kernel
theorem c174tlr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tlr.values = true := by
  decide +kernel
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c174tll c174tlr (by decide +kernel) c174tll_closed c174tlr_closed
theorem c174trl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trl.values = true := by
  decide +kernel
theorem c174trr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174trr.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c174trl c174trr (by decide +kernel) c174trl_closed c174trr_closed
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 2) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 23183365537
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1378ca040029df58a90000000ca040029db37c42a900000a040003de3281000136cde50000366f7940000f6cde50000366f180000000006000004def1802a90001de5005500efaa0
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x553db36bf015536cdafc055366f6bf0154000100cb1500076bf015476cdafc002cded9aa000ad9b66a8002b66f50e000a0001438002cdef50e016203b66a805880ef556
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1409420362626) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x136cded99db36cdf37bc077b66d9bda03b40038000), (unpackWindows 5 3 5 0xb1015455200028000), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 2) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1409420362626) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 1423365557
noncomputable def c176t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fccec00cc0effc4c32333b3f1c3c43f100c403003f30fc03c4ff1
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c176t⟩
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 1) c176t.values = true := by
  decide +kernel
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 2703365557
noncomputable def c177t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fccec00cc0effc4c32333b3f1c3c43f100c403003f30fc03c4ff1
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c177t⟩
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 1) c177t.values = true := by
  decide +kernel
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 3983365557
noncomputable def c178tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c40f1c3c40fc00c00f0c3c30fc
noncomputable def c178tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bccec00cc323fc7ff100c8c0e
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c178t⟩
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tl.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 1) c178tr.values = true := by
  decide +kernel
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 1) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 5263365557
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc403100c00fcc3f00f1
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c003c00ccceffc4c32303bcce
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 1) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 1) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 11663365557
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc403100c00fcc3f3031
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc00cc03f00ccceffc4c32303bcce
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 1) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 1) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 16783365557
noncomputable def c181t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffccec00cc0effc4c32333b3f1c3c43f100c403003f30fc03c4ff1
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c181t⟩
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  decide +kernel
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 18063365557
noncomputable def c182tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc403100c00fcc3f3031
noncomputable def c182tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff003300ccceffc4c32303bcce
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c182t⟩
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tl.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 1) c182tr.values = true := by
  decide +kernel
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 1) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 21903365557
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c3c4cf1f3c403100c00fcc3f00f1
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bccec00cc0e3fc7ff130cbc0e
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 1) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 1) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 143517577
noncomputable def c184t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5671b5b000159bd00c0005671b23015403b6a894828000382000a000143805500004030010dace2f400000032810000dacde540029db59a800000000600aa400076942a900000a0400b36b38c5
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1db56d6603b40038000), (unpackWindows 4 3 5 0x15455200028000), c184t⟩
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 2) c184t.values = true := by
  decide +kernel
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 143373597
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c70f100370fc00c003c03f0031
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0c330c8c0ec00f0c3
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 143381597
noncomputable def c186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc30f0f3c3303b0cd30cb00300340f1c3c70fc00c00fc00c40cd
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c186t⟩
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  decide +kernel
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 143389597
noncomputable def c187t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0c0030038c0ec00f0cdc3c40cd00c403003f30fc03c4c32
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c187t⟩
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 1) c187t.values = true := by
  decide +kernel
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 143413597
noncomputable def c188tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00c7c330003f300fc00cc30330000c0c030f00c0c330
noncomputable def c188tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c70cf1333c7ccf13c3c7f0f1c03c430f1cc3c40cf1
noncomputable def c188tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c188tll c188tlr
noncomputable def c188trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc38300e3c03bf00e0033700cd3f3c7fcf1c00343032
noncomputable def c188trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f0c03c3c0f0cc3c3f000cc0c33cc3bf30e3000fc0c3
noncomputable def c188tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c188trl c188trr
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c188t⟩
theorem c188tll_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tll.values = true := by
  decide +kernel
theorem c188tlr_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tlr.values = true := by
  decide +kernel
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c188tll c188tlr (by decide +kernel) c188tll_closed c188tlr_closed
theorem c188trl_closed : every (GhostNGram.checkLocal c188M c188S 2) c188trl.values = true := by
  decide +kernel
theorem c188trr_closed : every (GhostNGram.checkLocal c188M c188S 2) c188trr.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c188trl c188trr (by decide +kernel) c188trl_closed c188trr_closed
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 2) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 143437597
noncomputable def c189tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f1033403100c00fcc3f00f1
noncomputable def c189tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f303303b0030c0cf03
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c189t⟩
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tl.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 1) c189tr.values = true := by
  decide +kernel
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 1) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 143469597
noncomputable def c190t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3c00cc3230383c303f40f1c3c70fc00c00fc00c70fd
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c190t⟩
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  decide +kernel
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 143517597
noncomputable def c191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3c00cc3230383c303f40f1c3c70fc00c00fc00c70fd
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c191t⟩
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  decide +kernel
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 143573217
noncomputable def c192tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf130cc3c330c00c40330000c0c030f00c30330
noncomputable def c192tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c70cf1333c7f0f10c3c730f13c3c40cf1
noncomputable def c192tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c192tll c192tlr
noncomputable def c192trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00ec033430320c03b000dcf3c4fcf1ff3c400cd
noncomputable def c192trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf030fc0033030ff30e0cc3b330e3cc38c003
noncomputable def c192tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c192trl c192trr
noncomputable def c192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c192tl c192tr
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c192t⟩
theorem c192tll_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tll.values = true := by
  decide +kernel
theorem c192tlr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tlr.values = true := by
  decide +kernel
theorem c192tl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c192tll c192tlr (by decide +kernel) c192tll_closed c192tlr_closed
theorem c192trl_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trl.values = true := by
  decide +kernel
theorem c192trr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192trr.values = true := by
  decide +kernel
theorem c192tr_closed : every (GhostNGram.checkLocal c192M c192S 2) c192tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c192trl c192trr (by decide +kernel) c192trl_closed c192trr_closed
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 2) c192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c192tl c192tr (by decide +kernel) c192tl_closed c192tr_closed
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 143589217
noncomputable def c193tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf1cc3c4f0f1fc3c700f1000c30031003c430f1
noncomputable def c193tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x337fcf1c00373cf1333c7ccf10f3c4fcf1
noncomputable def c193tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c193tll c193tlr
noncomputable def c193trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00e30ccbc3320c0380332300cbc0320c0cb0332
noncomputable def c193trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf030fc0033030ff30e0cc3b330e3cc38c003
noncomputable def c193tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c193trl c193trr
noncomputable def c193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c193tl c193tr
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c193t⟩
theorem c193tll_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tll.values = true := by
  decide +kernel
theorem c193tlr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tlr.values = true := by
  decide +kernel
theorem c193tl_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c193tll c193tlr (by decide +kernel) c193tll_closed c193tlr_closed
theorem c193trl_closed : every (GhostNGram.checkLocal c193M c193S 2) c193trl.values = true := by
  decide +kernel
theorem c193trr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193trr.values = true := by
  decide +kernel
theorem c193tr_closed : every (GhostNGram.checkLocal c193M c193S 2) c193tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c193trl c193trr (by decide +kernel) c193trl_closed c193trr_closed
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 2) c193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c193tl c193tr (by decide +kernel) c193tl_closed c193tr_closed
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 143597217
noncomputable def c194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0cf03303b0030c0c0cdc3340f100c0031c3c4c32
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c194t⟩
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  decide +kernel
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 2703653217
noncomputable def c195tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf130fc3c3f0c00c403f0000c0c0f0f03c303f0
noncomputable def c195tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fc70ff133fc7f3f10cfc733f13cfc40ff1
noncomputable def c195tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c195tll c195tlr
noncomputable def c195trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cec03f430320c03b003dcffc4fff1fffc400fd
noncomputable def c195trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033fc00f3033ff3ce0cf3b33ce3cf38c003
noncomputable def c195tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c195trl c195trr
noncomputable def c195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c195tl c195tr
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c195t⟩
theorem c195tll_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tll.values = true := by
  decide +kernel
theorem c195tlr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tlr.values = true := by
  decide +kernel
theorem c195tl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c195tll c195tlr (by decide +kernel) c195tll_closed c195tlr_closed
theorem c195trl_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trl.values = true := by
  decide +kernel
theorem c195trr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195trr.values = true := by
  decide +kernel
theorem c195tr_closed : every (GhostNGram.checkLocal c195M c195S 2) c195tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c195trl c195trr (by decide +kernel) c195trl_closed c195trr_closed
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 2) c195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c195tl c195tr (by decide +kernel) c195tl_closed c195tr_closed
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 3983653217
noncomputable def c196tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff1f3fc43ff1c3fc700f103fc4cff1c00c7c3f0000c703f0000c003f030fc000f1
noncomputable def c196tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033fc0cf0000cf3cefcf38c0030cf3b000e0c03b00fdfffc400fd0c0cb33ce
noncomputable def c196t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c196tl c196tr
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c196t⟩
theorem c196tl_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tl.values = true := by
  decide +kernel
theorem c196tr_closed : every (GhostNGram.checkLocal c196M c196S 2) c196tr.values = true := by
  decide +kernel
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 2) c196t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c196tl c196tr (by decide +kernel) c196tl_closed c196tr_closed
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 5263653217
noncomputable def c197tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff1f3fc43ff1c3fc700f103fc4cff1c00c7c3f0000c703f0000c003f030fc000f1
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033fc0cf3000ff3ce0000f000fccf38300e0cf3b00fdfffc400fd0c0c8f3ce
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c197t⟩
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tl.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 2) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 2) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 11663653217
noncomputable def c198tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c70031003c4c3f0000c003f0c0fc3c3f0
noncomputable def c198tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc43ff1cffc4cff1f03c40ff1c3fc7cff1
noncomputable def c198tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c198tll c198tlr
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf033ff3033033f33033000c33033cc0cf3ce0cf3b33ce0c03800fdc03f43032cc03bf3ce
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c198t⟩
theorem c198tll_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tll.values = true := by
  decide +kernel
theorem c198tlr_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tlr.values = true := by
  decide +kernel
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c198tll c198tlr (by decide +kernel) c198tll_closed c198tlr_closed
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 2) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 2) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 16783653217
noncomputable def c199tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc73ff133fc40ff1c3fc7cff1003c7c3f0c00c703f0000c003f030fc300f1
noncomputable def c199tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fff03fff3ceccf38f3ce3000c300ecc03b00fdfffc400fd0c0c833ce
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c199t⟩
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tl.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tr.values = true := by
  decide +kernel
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 2) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 21903653217
noncomputable def c200tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f1c00c400f1c03c4c3f0000c003f0c0fc3c3f0
noncomputable def c200tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff1c3fc4cff1f3fc7f3f10cfc733f13cfc40ff1
noncomputable def c200tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c200tll c200tlr
noncomputable def c200trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ce0c03bf00e3c33b00fd3ffc7fff1003f43032
noncomputable def c200trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03ffc03f303fcc003ccf38f3cefcf3bc003
noncomputable def c200tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c200trl c200trr
noncomputable def c200t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c200tl c200tr
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c200t⟩
theorem c200tll_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tll.values = true := by
  decide +kernel
theorem c200tlr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tlr.values = true := by
  decide +kernel
theorem c200tl_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c200tll c200tlr (by decide +kernel) c200tll_closed c200tlr_closed
theorem c200trl_closed : every (GhostNGram.checkLocal c200M c200S 2) c200trl.values = true := by
  decide +kernel
theorem c200trr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200trr.values = true := by
  decide +kernel
theorem c200tr_closed : every (GhostNGram.checkLocal c200M c200S 2) c200tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c200trl c200trr (by decide +kernel) c200trl_closed c200trr_closed
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 2) c200t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c200tl c200tr (by decide +kernel) c200tl_closed c200tr_closed
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 1423661217
noncomputable def c201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fccec00cc0ec3f4c32333bff1cfc4ff1c3c403000c40f10fc40fd
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c201t⟩
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  decide +kernel
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 14223661217
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc40f100c0c3000c70f1
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffccec00cc0e03f70fd30c8cce
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 1) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 1) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 143677217
noncomputable def c203t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0cfc3303b0030f0c0fdc3f40f100c0031c3c4c32
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c203t⟩
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 1) c203t.values = true := by
  decide +kernel
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 3983685217
noncomputable def c204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc80f2c3c83f2c3c403200c003103c4c32
noncomputable def c204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f003003c0cf0f3b3ce30380cec338003
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c204t⟩
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tl.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 1) c204tr.values = true := by
  decide +kernel
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 1) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 7823685217
noncomputable def c205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00c00f0338c0ef03b0cef3c70f133c403100c303003c4c32
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c205t⟩
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  decide +kernel
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 14223733217
noncomputable def c206tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4c330f0cc300310c0c00330000c0c030f00c30330
noncomputable def c206tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf1c33c4ccf1f33c7f0f10c3c730f13c3c40cf1
noncomputable def c206tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c206tll c206tlr
noncomputable def c206trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc38300e3c03bf00e0033700cd3f3c7fcf1c00343032
noncomputable def c206trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff000cc0c3f030f00ce3cc3bf30e00338c003
noncomputable def c206tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c206trl c206trr
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c206t⟩
theorem c206tll_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tll.values = true := by
  decide +kernel
theorem c206tlr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tlr.values = true := by
  decide +kernel
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c206tll c206tlr (by decide +kernel) c206tll_closed c206tlr_closed
theorem c206trl_closed : every (GhostNGram.checkLocal c206M c206S 2) c206trl.values = true := by
  decide +kernel
theorem c206trr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206trr.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 2) c206tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c206trl c206trr (by decide +kernel) c206trl_closed c206trr_closed
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 2) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 14223757217
noncomputable def c207t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3033c0f003033b0ce0c0cc3203370cd03c403030c0031c3c4c0e
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c207t⟩
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  decide +kernel
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 14223821217
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f73f13fc7ff103c70f100c0c3000c43f1
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff33b00300ff0ce30c8c0e0338cce
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 1) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 1) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 14223837217
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c33f0f003033b0ce0f0cc3203f70fd03c403030c0031c3c4c0e
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 20623757217
noncomputable def c210tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f34c3cd30fc403f1c0fc403cd003c730f0c00c700f0000c000f00c3c300f1
noncomputable def c210tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f300fc3f03c3c0ccf03cfc0f30ce3000f00ce0c03800ce0c3380f03
noncomputable def c210t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c210tl c210tr
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c210t⟩
theorem c210tl_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tl.values = true := by
  decide +kernel
theorem c210tr_closed : every (GhostNGram.checkLocal c210M c210S 2) c210tr.values = true := by
  decide +kernel
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 2) c210t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c210tl c210tr (by decide +kernel) c210tl_closed c210tr_closed
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 20623813217
noncomputable def c211tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x156d5a5400056356950000000ca04aa40013ab82a900000a0400055a3281000b9ac6aa0002b6b1aa8000b1ac6aa000046ad1800000000060000036ad180000b9ab6aa0aab8019aa8
noncomputable def c211tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1540cd62dd5750000ccf015556d62dc0550000403521c000267c05556358b72a90001dc58002c6ad50e000b9ab5438002800050e01540cd5b754828000382000adab5438aab8013556
noncomputable def c211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22819593121) c211tl c211tr
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x320cd6b1ad5b500279ac6358b6b1cd5b1ab5b568000), (unpackWindows 5 3 5 0x1557015455200028000), c211t⟩
theorem c211tl_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tl.values = true := by
  decide +kernel
theorem c211tr_closed : every (GhostNGram.checkLocal c211M c211S 2) c211tr.values = true := by
  decide +kernel
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 2) c211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22819593121) c211tl c211tr (by decide +kernel) c211tl_closed c211tr_closed
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 20623837217
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0ff4c3fd30fc403f1c0fc403fd003c730f0c00c700f0000c000f00c3c300f1
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f300fc3fc3c3f0ccfc3cff0f30ce3000f00ce0c03800ce0c3380fc3
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 2) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 2) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 24463733217
noncomputable def c213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x34cf1f3c40f100c303000c70f1
noncomputable def c213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3c30f0ce303bc0e033b003
noncomputable def c213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c213tl c213tr
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c213t⟩
theorem c213tl_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tl.values = true := by
  decide +kernel
theorem c213tr_closed : every (GhostNGram.checkLocal c213M c213S 1) c213tr.values = true := by
  decide +kernel
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c213tl c213tr (by decide +kernel) c213tl_closed c213tr_closed
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 24463813217
noncomputable def c214tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca04002b6bdcd8000bdcf7360aa40000281000bdcb6aa0aa4001dcd80000000060000036ad1800001dcb4600aad801dcd8
noncomputable def c214tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5b57b9ec556ec0003b1405b65b5ec5016c0ee7b1400067b96950001968ca0400065b569500015ee5a5405503b9da1
noncomputable def c214tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89797249) c214tll c214tlr
noncomputable def c214trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550000403000bdcb5438aa400077162ab60075598002800050e522c0003b3405503b96ed520a0000e08002b6ad50e
noncomputable def c214trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15b500008f701555ee62dc05567b98b72a90004ecec05565b58b72ab60046cac002b6b1b2b000bdcc6cac05503b98b7
noncomputable def c214tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1410628323743) c214trl c214trr
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24536391365) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3b9eb6bd003b9ee6bdc83b9cb6bdcb5b568000), (unpackWindows 5 3 5 0x155b015455200028000), c214t⟩
theorem c214tll_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tll.values = true := by
  decide +kernel
theorem c214tlr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tlr.values = true := by
  decide +kernel
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89797249) c214tll c214tlr (by decide +kernel) c214tll_closed c214tlr_closed
theorem c214trl_closed : every (GhostNGram.checkLocal c214M c214S 2) c214trl.values = true := by
  decide +kernel
theorem c214trr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214trr.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 2) c214tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1410628323743) c214trl c214trr (by decide +kernel) c214trl_closed c214trr_closed
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 2) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24536391365) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c215M : Machine 4 := unpackMachine4 1423845337
noncomputable def c215t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cff038c32303b00333c40f1c3c400c00c303000c7cf1
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c215t⟩
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  decide +kernel
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 1423845537
noncomputable def c216tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc403c00c00f0c3c0031
noncomputable def c216tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc00f00f033ccceffc4c32303bcce
noncomputable def c216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c216tl c216tr
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c216t⟩
theorem c216tl_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tl.values = true := by
  decide +kernel
theorem c216tr_closed : every (GhostNGram.checkLocal c216M c216S 1) c216tr.values = true := by
  decide +kernel
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c216tl c216tr (by decide +kernel) c216tl_closed c216tr_closed
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 2703893217
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cff038c32303b003f3c70f133c403100c303003c400d
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 2703973217
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc403100c00f0c3c00f1
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc00f00f033ccce00f4c32303bcce
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 7823853217
noncomputable def c219tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c73cf1333c40cf1c33c7ccf1003c7c330c00c70330000c0033030cc300f1
noncomputable def c219tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfc033cc0c3fcc38c003f030c330eccc383032ff3c7000d0c038f30e
noncomputable def c219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c219tl c219tr
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c219t⟩
theorem c219tl_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tl.values = true := by
  decide +kernel
theorem c219tr_closed : every (GhostNGram.checkLocal c219M c219S 2) c219tr.values = true := by
  decide +kernel
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 2) c219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c219tl c219tr (by decide +kernel) c219tl_closed c219tr_closed
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 7823861217
noncomputable def c220tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f3000c43310cc333000c0c30f0c0f30
noncomputable def c220tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333730d03370cd003700d33c7cf10fc430d
noncomputable def c220tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c220tll c220tlr
noncomputable def c220trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333bc0e3c3bf0e33c8ff20f34c323cc8c0e
noncomputable def c220trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfcf0f00fc00f303c30f30f
noncomputable def c220tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c220trl c220trr
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c220t⟩
theorem c220tll_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tll.values = true := by
  decide +kernel
theorem c220tlr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tlr.values = true := by
  decide +kernel
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c220tll c220tlr (by decide +kernel) c220tll_closed c220tlr_closed
theorem c220trl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220trl.values = true := by
  decide +kernel
theorem c220trr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220trr.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c220trl c220trr (by decide +kernel) c220trl_closed c220trr_closed
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 7823869217
noncomputable def c221tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c7cf103c40310cc70f13cc0330ccc0c3000c3030f0c3f30
noncomputable def c221tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c83f23cc8c320cc80f20f34ccdf3340cd003430dc334032
noncomputable def c221tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c221tll c221tlr
noncomputable def c221trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0030f380ce3338fce3c3830ecc38c0e003b00ef03bf0e
noncomputable def c221trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cf0c3f30fc33f3c3003f0c3cc0c0c30f0f00f
noncomputable def c221tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c221trl c221trr
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c221t⟩
theorem c221tll_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tll.values = true := by
  decide +kernel
theorem c221tlr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tlr.values = true := by
  decide +kernel
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c221tll c221tlr (by decide +kernel) c221tll_closed c221tlr_closed
theorem c221trl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221trl.values = true := by
  decide +kernel
theorem c221trr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221trr.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c221trl c221trr (by decide +kernel) c221trl_closed c221trr_closed
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 7823877217
noncomputable def c222tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1fcc00310cc4330ccc0c3000c3030f0c0f30
noncomputable def c222tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc323cc8ccdf3343cd0c340cdf3c43f100370cd
noncomputable def c222tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c222tll c222tlr
noncomputable def c222trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303cc0cfce000f0033c3bf0e3fc8c0ef038cce
noncomputable def c222trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f30f033f0cf003f00fc30c3c3cf0c30f
noncomputable def c222tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c222trl c222trr
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c222t⟩
theorem c222tll_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tll.values = true := by
  decide +kernel
theorem c222tlr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tlr.values = true := by
  decide +kernel
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c222tll c222tlr (by decide +kernel) c222tll_closed c222tlr_closed
theorem c222trl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222trl.values = true := by
  decide +kernel
theorem c222trr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222trr.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c222trl c222trr (by decide +kernel) c222trl_closed c222trr_closed
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 7823893217
noncomputable def c223tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf130cc3c330c00c40330000c0c030f00c30330
noncomputable def c223tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c70cf1333c7f0f10c3c730f13c3c40cf1
noncomputable def c223tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c223tll c223tlr
noncomputable def c223trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330e0c038f00efc03b000dcf3c4fcf1ff3c43032
noncomputable def c223trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc033fc0c30033fc0033cc3bf30e3000cc0c3
noncomputable def c223tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c223trl c223trr
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c223t⟩
theorem c223tll_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tll.values = true := by
  decide +kernel
theorem c223tlr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tlr.values = true := by
  decide +kernel
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c223tll c223tlr (by decide +kernel) c223tll_closed c223tlr_closed
theorem c223trl_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trl.values = true := by
  decide +kernel
theorem c223trr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223trr.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 2) c223tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c223trl c223trr (by decide +kernel) c223trl_closed c223trr_closed
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 2) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 7823901217
noncomputable def c224tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1170ca04000558c281000b58baaa0aa400002810000000ca04002822eaa8016e08baaa0000562e18000000000600000322e180015403bb280002b22eaa8
noncomputable def c224tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb750012df10155564b7c4aae45d5945000b17559740550012df1000a7766ea4aae00009450000eab185400045d5615bab80002474aae3aac945
noncomputable def c224tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61522561) c224tll c224tlr
noncomputable def c224trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2ab7175632805b80ee5662ab6000232aead80008ca2ab6eab2328002d62e50e000aeab22c8002822e50e520a0000e08002800050e000ac8b9438002c5d58b2
noncomputable def c224trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x55559176f0154eac5dbc0553ab1e3b01540045dbcb75001176f2dd4001f8ec0550011e3b2a90001dc5c00055917170000eac5c5c0555591e3b
noncomputable def c224tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014787) c224trl c224trr
noncomputable def c224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22878563825) c224tl c224tr
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x11755d58d591002358b9917022e01dceab00038000), (unpackWindows 6 3 5 0x5b96ea015455200028000), c224t⟩
theorem c224tll_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tll.values = true := by
  decide +kernel
theorem c224tlr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tlr.values = true := by
  decide +kernel
theorem c224tl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61522561) c224tll c224tlr (by decide +kernel) c224tll_closed c224tlr_closed
theorem c224trl_closed : every (GhostNGram.checkLocal c224M c224S 2) c224trl.values = true := by
  decide +kernel
theorem c224trr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224trr.values = true := by
  decide +kernel
theorem c224tr_closed : every (GhostNGram.checkLocal c224M c224S 2) c224tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014787) c224trl c224trr (by decide +kernel) c224trl_closed c224trr_closed
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 2) c224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22878563825) c224tl c224tr (by decide +kernel) c224tl_closed c224tr_closed
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 7823917217
noncomputable def c225tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c73cf1333c40cf1c33c7ccf1003c7c330c00c70330000c0033030cc300f1
noncomputable def c225tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f00cf3030cc003f000fc0c33cc38330eccc383032ff3c7000d0c03bf30e
noncomputable def c225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c225tl c225tr
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c225t⟩
theorem c225tl_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tl.values = true := by
  decide +kernel
theorem c225tr_closed : every (GhostNGram.checkLocal c225M c225S 2) c225tr.values = true := by
  decide +kernel
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 2) c225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c225tl c225tr (by decide +kernel) c225tl_closed c225tr_closed
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 7823949217
noncomputable def c226tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f3000c43310cc333000c0c30f0c0f30
noncomputable def c226tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f403d33c7cf10fc433d
noncomputable def c226tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c226tll c226tlr
noncomputable def c226trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f38f0efc38cce3fc8c0e30c8f3233cbc0e
noncomputable def c226trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3f00fcc0f0c3cf0f30f
noncomputable def c226tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c226trl c226trr
noncomputable def c226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c226tl c226tr
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c226t⟩
theorem c226tll_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tll.values = true := by
  decide +kernel
theorem c226tlr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tlr.values = true := by
  decide +kernel
theorem c226tl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c226tll c226tlr (by decide +kernel) c226tll_closed c226tlr_closed
theorem c226trl_closed : every (GhostNGram.checkLocal c226M c226S 1) c226trl.values = true := by
  decide +kernel
theorem c226trr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226trr.values = true := by
  decide +kernel
theorem c226tr_closed : every (GhostNGram.checkLocal c226M c226S 1) c226tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c226trl c226trr (by decide +kernel) c226trl_closed c226trr_closed
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c226tl c226tr (by decide +kernel) c226tl_closed c226tr_closed
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 7823981217
noncomputable def c227tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4cf100c433103c73303cc3c3000c0c300cc3f30
noncomputable def c227tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff40fdc3f4cfdffc403d0fc73f13fc433d
noncomputable def c227tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c227tll c227tlr
noncomputable def c227trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333bccef038f0efc38cf23fc8c323ff7ffd3cc8c0e
noncomputable def c227trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f30f033f0cfc30f3c3ff3b003cc0f00f
noncomputable def c227tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c227trl c227trr
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c227t⟩
theorem c227tll_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tll.values = true := by
  decide +kernel
theorem c227tlr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tlr.values = true := by
  decide +kernel
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c227tll c227tlr (by decide +kernel) c227tll_closed c227tlr_closed
theorem c227trl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227trl.values = true := by
  decide +kernel
theorem c227trr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227trr.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c227trl c227trr (by decide +kernel) c227trl_closed c227trr_closed
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 7823997217
noncomputable def c228tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c73cf1333c40cf1c33c7ccf1003c7c330c00c70330000c0033030cc300f1
noncomputable def c228tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfc033cc0c3fcc38c003f030c330eccc383032ff3c7003d0c038f30e
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c228t⟩
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tl.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 2) c228tr.values = true := by
  decide +kernel
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 2) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 9103853217
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc320c3730d0fc40f1c3c73f1ccc4c310cc43f000c00f000c4f31
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f3f3cfc33f00f033cccf3f38c0e3338ff233cbcf2ffcb003
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 1) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 9103893217
noncomputable def c230tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca04aa40000281ec900000a04b757dcccc0000000006000007dcc1800155f733302f757dcccc0
noncomputable def c230tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbdeee666ea405bb999ba92deee666ea40029feeba90001ffb985405500eeda1876403bb684002b999ba9
noncomputable def c230tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 60306049) c230tlll c230tllr
noncomputable def c230tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x920a0000e0aea87fee675520a0000e0aea81fee675baa00fb99d4aa81fee6752aa1ffb99d550e80f4bc9543a7fbaf2550e8014bc92aa07fffae6ea8001feb92aa003ffae6ea800ffeb9baa07fffae4aa803ee675
noncomputable def c230tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732292054713) c230tll c230tlr
noncomputable def c230trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16ff73159a1db8000fd2876e001ff4805b80fffba000bf731438aad8007fbaecb6001feea1db80fffba
noncomputable def c230trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xec90001dc5e1d900004032a90001dc5d50e80ff97ebdeff73159950e800097e543a001e5f80550000403
noncomputable def c230trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789197931878) c230trll c230trlr
noncomputable def c230trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8764001e9fc05500ff76f876403fddbc0029fff75f543a007dd7d50e80ff75f543a7ffdd7cb757fee833bdd47fba0cc0557fee83301547fba0cc05503ee8332dd40fba0cef7503ee8332dd47fba0cef757fee833
noncomputable def c230tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2325993228831) c230trl c230trr
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1fff01fe007fff71fee07ddf7300038000), (unpackWindows 14 3 5 0x150edef72dee02de1d95d502aa17ba8b7500aaec9055200028000), c230t⟩
theorem c230tlll_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tlll.values = true := by
  decide +kernel
theorem c230tllr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tllr.values = true := by
  decide +kernel
theorem c230tll_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 60306049) c230tlll c230tllr (by decide +kernel) c230tlll_closed c230tllr_closed
theorem c230tlr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tlr.values = true := by
  decide +kernel
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732292054713) c230tll c230tlr (by decide +kernel) c230tll_closed c230tlr_closed
theorem c230trll_closed : every (GhostNGram.checkLocal c230M c230S 2) c230trll.values = true := by
  decide +kernel
theorem c230trlr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230trlr.values = true := by
  decide +kernel
theorem c230trl_closed : every (GhostNGram.checkLocal c230M c230S 2) c230trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789197931878) c230trll c230trlr (by decide +kernel) c230trll_closed c230trlr_closed
theorem c230trr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230trr.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2325993228831) c230trl c230trr (by decide +kernel) c230trl_closed c230trr_closed
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 2) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 9103973217
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x520a0000e08002800050e015403baa840029eee9a9000b77426a400039a32810000ebb9a54aa40000281000000006000005dcd1800000000ca040005eee695
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x29ef774f015403ddd5c0553aee83701557bba0dc002ddd774f01677bbaf0805500004032aaa001eee805980f7bba0166ebbaf08aa40007717
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 769447182) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x3def775c07bdeee75dd77340038000), (unpackWindows 4 3 5 0x15455200028000), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 2) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 769447182) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 10383853217
noncomputable def c232tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5b00fb7c100112aedf04aa400002810000000ca04004332c81d0220c9576c00884a55db000000000600b680007db0022009576c00885599db0
noncomputable def c232tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x878252aaa021ec94aaa80004aacca22d9e004aaa8087d592aaa0000ccb0e08002800050e016c03b21940044aac865520a0000e0805500ecca2
noncomputable def c232tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1127462849) c232tll c232tlr
noncomputable def c232trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa400076170001566585c05500004030001961d00c0005599403021ec9555b8087ca5556e000b2ab3368b67800756e021e09555b8087d59956e
noncomputable def c232trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x43d52ab259d0f5025295743d4c94a55d0f54a52957001129558fd0f50012957000a7666cac05b025563f0010c9558fd0f55592957
noncomputable def c232tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3089423665439) c232trl c232trr
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36450937514) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2accca5564aa0956529325204a55648009332c955803b00038000), (unpackWindows 8 3 5 0x16c5b3c08780aa2a9000200028000), c232t⟩
theorem c232tll_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tll.values = true := by
  decide +kernel
theorem c232tlr_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tlr.values = true := by
  decide +kernel
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1127462849) c232tll c232tlr (by decide +kernel) c232tll_closed c232tlr_closed
theorem c232trl_closed : every (GhostNGram.checkLocal c232M c232S 2) c232trl.values = true := by
  decide +kernel
theorem c232trr_closed : every (GhostNGram.checkLocal c232M c232S 2) c232trr.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3089423665439) c232trl c232trr (by decide +kernel) c232trl_closed c232trr_closed
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 2) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36450937514) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 10383973217
noncomputable def c233tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc00c43ff0cffc30ff030fc00ff033fc03cf0c33c0ccf0303c00030003c300f0033c33cf0
noncomputable def c233tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf43ff1cffc70ff1ccfc40ff133fc4c3f100fc703f1c03c70331c3cc400f1c33c433f1
noncomputable def c233tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199729) c233tlll c233tllr
noncomputable def c233tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ff40ffdc3ff703fdc33f403fd30ff4cf3d03cf70f3dc0cf40c3dc30f4033d30cf700fd
noncomputable def c233tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f32c3cc8cf323ccc83332cccc80f32c0cc8fc3200cc83c32cc0c8f032cf0c8c332
noncomputable def c233tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c233tlrl c233tlrr
noncomputable def c233tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c233tll c233tlr
noncomputable def c233trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33b30ce3c3383f0e30c38330e0c338030e0c0383c0e0cfc8ff320c3c83cf20ffcb030e
noncomputable def c233trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc330cc0c30330c00c330c0ccf03c030cc003cff38ffce3cf38fcce0cf3b33ce0ff38cc03
noncomputable def c233trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212174) c233trll c233trlr
noncomputable def c233trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf033f00cf3033fcf0ff0c3ccf0f0033fcc0ff003ccc0f33f0c3cc3cf30cc3c33003cc30f
noncomputable def c233trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfcfc3f3ccfcff0f3f03cf30f3c0fcfcf33fcccf0f33f0ccfcc33c0ccf3333c03cf
noncomputable def c233trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12495) c233trrl c233trrr
noncomputable def c233tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52419) c233trl c233trr
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 6 3 2 0x3f30ccc00), c233t⟩
theorem c233tlll_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tlll.values = true := by
  decide +kernel
theorem c233tllr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tllr.values = true := by
  decide +kernel
theorem c233tll_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199729) c233tlll c233tllr (by decide +kernel) c233tlll_closed c233tllr_closed
theorem c233tlrl_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tlrl.values = true := by
  decide +kernel
theorem c233tlrr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tlrr.values = true := by
  decide +kernel
theorem c233tlr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c233tlrl c233tlrr (by decide +kernel) c233tlrl_closed c233tlrr_closed
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c233tll c233tlr (by decide +kernel) c233tll_closed c233tlr_closed
theorem c233trll_closed : every (GhostNGram.checkLocal c233M c233S 2) c233trll.values = true := by
  decide +kernel
theorem c233trlr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233trlr.values = true := by
  decide +kernel
theorem c233trl_closed : every (GhostNGram.checkLocal c233M c233S 2) c233trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212174) c233trll c233trlr (by decide +kernel) c233trll_closed c233trlr_closed
theorem c233trrl_closed : every (GhostNGram.checkLocal c233M c233S 2) c233trrl.values = true := by
  decide +kernel
theorem c233trrr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233trrr.values = true := by
  decide +kernel
theorem c233trr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12495) c233trrl c233trrr (by decide +kernel) c233trrl_closed c233trrr_closed
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52419) c233trl c233trr (by decide +kernel) c233trl_closed c233trr_closed
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 2) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 11663845217
noncomputable def c234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf0c0f3033c0cc3230380f100c0031c3c7003
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c234t⟩
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  decide +kernel
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 14223845337
noncomputable def c235tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c7c0f1c00c400f1c03c4000cc0030c030000c30030f00c0300c
noncomputable def c235tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff00fffc038c003f000c300ecc03bf0f1cc3c4f0f10c0c8f00e
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c235t⟩
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tl.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tr.values = true := by
  decide +kernel
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 2) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 20623861217
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x337ff100373f1c3c43f13fc40313fc3ff00fc003033c3cf0cfc00f1
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ff03ff0ffc00cfceff3b03f3338c323038fcd0f373cdff37cce
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 20623869217
noncomputable def c237tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0cf000c00f0c3c3cf0
noncomputable def c237tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf37ff10f373f103c70f10fc4ff1
noncomputable def c237tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c237tll c237tlr
noncomputable def c237trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ce333bcce0f380ceff34c32303b0ce
noncomputable def c237trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fff3b00300fc0ff
noncomputable def c237tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c237trl c237trr
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c237t⟩
theorem c237tll_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tll.values = true := by
  decide +kernel
theorem c237tlr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tlr.values = true := by
  decide +kernel
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c237tll c237tlr (by decide +kernel) c237tll_closed c237tlr_closed
theorem c237trl_closed : every (GhostNGram.checkLocal c237M c237S 1) c237trl.values = true := by
  decide +kernel
theorem c237trr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237trr.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 1) c237tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c237trl c237trr (by decide +kernel) c237trl_closed c237trr_closed
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 20623877217
noncomputable def c238tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cd3fc7ff10fc40f1c3c73f1ffc33f03fc3cf000c0cf00fc0031
noncomputable def c238tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff03ff003c0ff0ff3f38ccef338c323f37fcd303bfce
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c238t⟩
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tl.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 1) c238tr.values = true := by
  decide +kernel
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 20623901217
noncomputable def c239tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x29df7aa9000199b1854000473361500013630a0400000032810001178ca04000666c281000b38e66a005a80f99a8000ac8e66a00004e2f18000000000600000322f180015403bee80aa40000281
noncomputable def c239tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x556671cbf2d54001f2fc0554d91cbf00013645e5c05500004032a90001de5c0006671797000b1cce2c8002e66c8b2000a7cce2c8002b22f50e520a0000e08002800050e000b38bd43805a80ef55e
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 703805013) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x4e39647203e63999f33cce33646717b22f01df99b00038000), (unpackWindows 5 3 5 0xb5015455200028000), c239t⟩
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 2) c239tl.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 2) c239tr.values = true := by
  decide +kernel
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 2) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 703805013) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 20623909217
noncomputable def c240tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcffc0cff00ffc00ff0ccfc0f3f0c3fc0c3f000fc303f00f3c000300c3c330f0cf3c033f0
noncomputable def c240tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30034000dc00343ff1c3fc4cff1cffc703f1c03c70cf1c3cc70031c30c70331003c40ff1
noncomputable def c240tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c240tlll c240tllr
noncomputable def c240tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3703cd30f370ccdc03340ccd00f34cf0d03c370f0dc0c370c0d33034030d30c3400cd
noncomputable def c240tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30332cf0c80332330c80c32c30c83c320c0cb0032300cb3fcd33f343fcd000cb3032
noncomputable def c240tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200653) c240tlrl c240tlrr
noncomputable def c240tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c240tll c240tlr
noncomputable def c240trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c380f0ec3c383c0e0ffc8300e0cc383cf2cfcc830f233cc8333203ccb0f320fcc833f2
noncomputable def c240trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0c30030f00c330c0cc0033300ccf03cff38f3ce0ff3833ce0c3383cceccf38ffce
noncomputable def c240trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c240trll c240trlr
noncomputable def c240trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cfccc3f30cfccfc303f0f0fc3300ff03c3cf30c03c33330f30c30330f0cc30f30cc3c3
noncomputable def c240trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfffc3ffccffff0fff03ff30ffc0ffff33ff0cff333ffc0ffc03fcc0ff033fc03ff
noncomputable def c240trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 255) c240trrl c240trrr
noncomputable def c240tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12483) c240trl c240trr
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 6 3 2 0x3f30ccc00), c240t⟩
theorem c240tlll_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tlll.values = true := by
  decide +kernel
theorem c240tllr_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tllr.values = true := by
  decide +kernel
theorem c240tll_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c240tlll c240tllr (by decide +kernel) c240tlll_closed c240tllr_closed
theorem c240tlrl_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tlrl.values = true := by
  decide +kernel
theorem c240tlrr_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tlrr.values = true := by
  decide +kernel
theorem c240tlr_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200653) c240tlrl c240tlrr (by decide +kernel) c240tlrl_closed c240tlrr_closed
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c240tll c240tlr (by decide +kernel) c240tll_closed c240tlr_closed
theorem c240trll_closed : every (GhostNGram.checkLocal c240M c240S 2) c240trll.values = true := by
  decide +kernel
theorem c240trlr_closed : every (GhostNGram.checkLocal c240M c240S 2) c240trlr.values = true := by
  decide +kernel
theorem c240trl_closed : every (GhostNGram.checkLocal c240M c240S 2) c240trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c240trll c240trlr (by decide +kernel) c240trll_closed c240trlr_closed
theorem c240trrl_closed : every (GhostNGram.checkLocal c240M c240S 2) c240trrl.values = true := by
  decide +kernel
theorem c240trrr_closed : every (GhostNGram.checkLocal c240M c240S 2) c240trrr.values = true := by
  decide +kernel
theorem c240trr_closed : every (GhostNGram.checkLocal c240M c240S 2) c240trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 255) c240trrl c240trrr (by decide +kernel) c240trrl_closed c240trrr_closed
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 2) c240tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12483) c240trl c240trr (by decide +kernel) c240trl_closed c240trr_closed
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 2) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 20623917217
noncomputable def c241tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf0c33c0ccf00f3c0f0f0000c030f0cc3c00cf0
noncomputable def c241tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff03cfc03ff0cffc033f000fc303f030fc333f0
noncomputable def c241tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64752) c241tlll c241tllr
noncomputable def c241tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff10cfc733f103fc703f1003c700f100fc4c3f1
noncomputable def c241tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fcd0cf3733cd03f3703cd0ffc73ff100f34c3cd
noncomputable def c241tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c241tlrl c241tlrr
noncomputable def c241tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c241tll c241tlr
noncomputable def c241trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccecc338f0ce0f338300e0ff373fcd0c0c830ce
noncomputable def c241trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f033ff38c00303c0c3fce0cf3b33ce3cf3b3fce
noncomputable def c241trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64718) c241trll c241trlr
noncomputable def c241trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffc3cfccf3ff3cffc03f0fc0f3f03300fc0f3f
noncomputable def c241trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fffc3ff33fffccff303ffc0ff333fcc3ff
noncomputable def c241trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196863) c241trrl c241trrr
noncomputable def c241tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52995) c241trl c241trr
noncomputable def c241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c241tl c241tr
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 6 3 2 0x3f30ccc00), c241t⟩
theorem c241tlll_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tlll.values = true := by
  decide +kernel
theorem c241tllr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tllr.values = true := by
  decide +kernel
theorem c241tll_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64752) c241tlll c241tllr (by decide +kernel) c241tlll_closed c241tllr_closed
theorem c241tlrl_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tlrl.values = true := by
  decide +kernel
theorem c241tlrr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tlrr.values = true := by
  decide +kernel
theorem c241tlr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c241tlrl c241tlrr (by decide +kernel) c241tlrl_closed c241tlrr_closed
theorem c241tl_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c241tll c241tlr (by decide +kernel) c241tll_closed c241tlr_closed
theorem c241trll_closed : every (GhostNGram.checkLocal c241M c241S 2) c241trll.values = true := by
  decide +kernel
theorem c241trlr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241trlr.values = true := by
  decide +kernel
theorem c241trl_closed : every (GhostNGram.checkLocal c241M c241S 2) c241trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64718) c241trll c241trlr (by decide +kernel) c241trll_closed c241trlr_closed
theorem c241trrl_closed : every (GhostNGram.checkLocal c241M c241S 2) c241trrl.values = true := by
  decide +kernel
theorem c241trrr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241trrr.values = true := by
  decide +kernel
theorem c241trr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196863) c241trrl c241trrr (by decide +kernel) c241trrl_closed c241trrr_closed
theorem c241tr_closed : every (GhostNGram.checkLocal c241M c241S 2) c241tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52995) c241trl c241trr (by decide +kernel) c241trl_closed c241trr_closed
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 2) c241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c241tl c241tr (by decide +kernel) c241tl_closed c241tr_closed
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 20623949217
noncomputable def c242tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc40f1c3c73f1ffc33f03fc3cf000c0cf00fc0031
noncomputable def c242tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0fffcec00c0fff338c0e333bffdcff4ffd30c8fce
noncomputable def c242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c242tl c242tr
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c242t⟩
theorem c242tl_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tl.values = true := by
  decide +kernel
theorem c242tr_closed : every (GhostNGram.checkLocal c242M c242S 1) c242tr.values = true := by
  decide +kernel
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c242tl c242tr (by decide +kernel) c242tl_closed c242tr_closed
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 20623981217
noncomputable def c243tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc40f1c3c73f1ffc33f03fc3cf000c0cf00fc0031
noncomputable def c243tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0fffcec00c0fff338c0e333bffdcff4ffd30c8fce
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c243t⟩
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tl.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 1) c243tr.values = true := by
  decide +kernel
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 20623989217
noncomputable def c244tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf13ffc300310ffc30ff033fc33ff03cfc033f0ccfc303f0000c003f030fc00ff0
noncomputable def c244tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff2cfff4303233ff40ffdc3ff43ffdc0ff73ff100ff4cff103fc70ff10ffc4c3fd
noncomputable def c244tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c244tll c244tlr
noncomputable def c244trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc33ff38c0030ff3b0fce33f3b3fce3cf3833ceccf3b3ff233fc83ff20c0380fce
noncomputable def c244trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfffc3ffccffff0fff03ff30ffc0ffff03ff00ff303ff3fc333f0c3fc3003fc03ff
noncomputable def c244tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200643) c244trl c244trr
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200690) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c244t⟩
theorem c244tll_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tll.values = true := by
  decide +kernel
theorem c244tlr_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tlr.values = true := by
  decide +kernel
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c244tll c244tlr (by decide +kernel) c244tll_closed c244tlr_closed
theorem c244trl_closed : every (GhostNGram.checkLocal c244M c244S 2) c244trl.values = true := by
  decide +kernel
theorem c244trr_closed : every (GhostNGram.checkLocal c244M c244S 2) c244trr.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200643) c244trl c244trr (by decide +kernel) c244trl_closed c244trr_closed
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 2) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200690) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 20623997217
noncomputable def c245tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff03ffc0cff003fc30ff00ffc033f0ccfc303f0000c003f030fc0f3f0
noncomputable def c245tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff70ffd00ff703fd30ff4cff10ffc40ff1003c700f1c3fc73ff1
noncomputable def c245tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c245tll c245tlr
noncomputable def c245trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc3c3f0cffce0ff3b3fce3000c33ceccf3830320fff73ffd0c038f3ce
noncomputable def c245trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33fffcffff0ffc0fffc3ffcc0fff03fc00ff0ff0f3fc3c03fcc3ff
noncomputable def c245tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53187) c245trl c245trr
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c245t⟩
theorem c245tll_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tll.values = true := by
  decide +kernel
theorem c245tlr_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tlr.values = true := by
  decide +kernel
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c245tll c245tlr (by decide +kernel) c245tll_closed c245tlr_closed
theorem c245trl_closed : every (GhostNGram.checkLocal c245M c245S 2) c245trl.values = true := by
  decide +kernel
theorem c245trr_closed : every (GhostNGram.checkLocal c245M c245S 2) c245trr.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53187) c245trl c245trr (by decide +kernel) c245trl_closed c245trr_closed
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 2) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 21903845217
noncomputable def c246tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1f3c43f1cfc70f100c003103c4cf1
noncomputable def c246tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc00f03f03fccce30c8c0ef03bcce
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c246t⟩
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tl.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 1) c246tr.values = true := by
  decide +kernel
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 23183973217
noncomputable def c247tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fd0ffc73ff1c3fc700f103fc4cff1c00c43ff0cffc30ff0000c00ff033fc000f1
noncomputable def c247tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff2c3fc8cff23cfc833f2ccfc80ff2c0fc8303200fcb0ffd30ff40ffd33ff4c3f2
noncomputable def c247tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c247tll c247tlr
noncomputable def c247trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfc303f0f0fc33ff383fcecff38c003c3f38f3ce03f3833ce3ffc8300eccf38cfce
noncomputable def c247trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ffff3ffc3fffc3fffc3ff03ffccfffc0fffc0ff00fff00ffcff0c00ff303fcc3ff
noncomputable def c247tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16323) c247trl c247trr
noncomputable def c247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c247tl c247tr
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c247t⟩
theorem c247tll_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tll.values = true := by
  decide +kernel
theorem c247tlr_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tlr.values = true := by
  decide +kernel
theorem c247tl_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c247tll c247tlr (by decide +kernel) c247tll_closed c247tlr_closed
theorem c247trl_closed : every (GhostNGram.checkLocal c247M c247S 2) c247trl.values = true := by
  decide +kernel
theorem c247trr_closed : every (GhostNGram.checkLocal c247M c247S 2) c247trr.values = true := by
  decide +kernel
theorem c247tr_closed : every (GhostNGram.checkLocal c247M c247S 2) c247tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16323) c247trl c247trr (by decide +kernel) c247trl_closed c247trr_closed
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 2) c247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c247tl c247tr (by decide +kernel) c247tl_closed c247tr_closed
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 24463893217
noncomputable def c248tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c7c330c00c400f100cc30330000c0c030f00c0c330
noncomputable def c248tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c7ccf10f3c73cf1033c70cf1cc3c4f0f1fc3c4ccf1
noncomputable def c248tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c248tll c248tlr
noncomputable def c248trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc3bf00e0cc3b330e0c0c8300ec003400cdc0334f00e
noncomputable def c248trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03fcc3c3f0f0c00fff030c03c33000fc0033030f03c3
noncomputable def c248tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258830) c248trl c248trr
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c248t⟩
theorem c248tll_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tll.values = true := by
  decide +kernel
theorem c248tlr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tlr.values = true := by
  decide +kernel
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c248tll c248tlr (by decide +kernel) c248tll_closed c248tlr_closed
theorem c248trl_closed : every (GhostNGram.checkLocal c248M c248S 2) c248trl.values = true := by
  decide +kernel
theorem c248trr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248trr.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 2) c248tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258830) c248trl c248trr (by decide +kernel) c248trl_closed c248trr_closed
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 2) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 205765217
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c002303bc0ec3c4cf100c303003c7cf1
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 205973217
noncomputable def c250tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xaaaac9b26a0aaab26c9a872aac9b26a1ca7326c9a8000ac9b26a0aa7326c9a8aa9cc9b26a1caa820c9a8aa9c08326a0aaa820c9a82a9c08326a000000001800000c9b0600002820c9a8729c08326a2aaa820c9a8
noncomputable def c250tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x155064d9554e50010655555400419555554d93ab90155364eae54e54d93ab9015400419554e54193ab955540042ae40554193ab90154001aa840004d832810001064d8540004d9361553940042ae55554193ab9
noncomputable def c250tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c250tll c250tlr
noncomputable def c250trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2aaa0831539ca7020c54eaa9c083153aaaa8000842aa9c0002109caa80008422a9c0831538aaa800081a000a0001438002b26c50e5555364d95555541936550155364d9554e54d936552a900000c09ca70000842
noncomputable def c250trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5555364dccc0554d937335395364dccd4e5419373355540041ccc05541937335555064dccc055000040372aac9b153aaaab26c54eaa9cc9b153aaaa820c54e2a9cc9b1539ca7326c54e2aaac9b15394e50010733
noncomputable def c250tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1969915741518) c250trl c250trr
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1435930015317) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26c9c1930020c9b01060000), (unpackWindows 11 3 5 0x15555caa9555aa9ce538aa72aaa539402a80028000), c250t⟩
theorem c250tll_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tll.values = true := by
  decide +kernel
theorem c250tlr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tlr.values = true := by
  decide +kernel
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c250tll c250tlr (by decide +kernel) c250tll_closed c250tlr_closed
theorem c250trl_closed : every (GhostNGram.checkLocal c250M c250S 2) c250trl.values = true := by
  decide +kernel
theorem c250trr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250trr.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 2) c250tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1969915741518) c250trl c250trr (by decide +kernel) c250trl_closed c250trr_closed
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 2) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1435930015317) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 7885997217
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00c000f0c03b30023c008c003c0008c00d0c0343031000c0c031003c4c002
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 2) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 20685997217
noncomputable def c252tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc4000d33cc43c3103cc400f1030c4c0310c0c430f0000c000f0000c4cc31
noncomputable def c252tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0080c020c00b00023000b300200f340f0d33c34cc0d0c0340c0d0f0340002
noncomputable def c252tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c252tll c252tlr
noncomputable def c252trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf0b33c200f0b3f023fc0b03c233c080f02c3c0b3c02330083c023f0083f02
noncomputable def c252trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03f330fccf030f00c0f03000fc30030300c00030f03830ce3000ccc03
noncomputable def c252tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c252trl c252trr
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199682) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c252t⟩
theorem c252tll_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tll.values = true := by
  decide +kernel
theorem c252tlr_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tlr.values = true := by
  decide +kernel
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c252tll c252tlr (by decide +kernel) c252tll_closed c252tlr_closed
theorem c252trl_closed : every (GhostNGram.checkLocal c252M c252S 2) c252trl.values = true := by
  decide +kernel
theorem c252trr_closed : every (GhostNGram.checkLocal c252M c252S 2) c252trr.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c252trl c252trr (by decide +kernel) c252trl_closed c252trr_closed
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 2) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199682) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c253M : Machine 4 := unpackMachine4 2766053217
noncomputable def c253tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1978ca04bb602d1fc8ded80b47f200000003281015967aff20bb600cffc8000000006000003f2f180000a0b3f2c37b600cffc8
noncomputable def c253tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x37bdda3fdb1def667ff6c405dda3fdb12ef768ff6c405d99ffdb1db240002a640560006ea1000af5ff6c4bbd99ffdb1
noncomputable def c253tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94345109) c253tll c253tlr
noncomputable def c253trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xace8000b1a64aa0000c08002800060e000afcbd83805600167f5db240019f576c90000ad92b240b3d794ac40000302
noncomputable def c253trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x37b600169472ed80b3e4bf7b6000693f015967e64ff7bd82d167e2ef6033d9fb7bd80cf67e2ef60b459f80560000403
noncomputable def c253tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25193002622) c253trl c253trr
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3764807362749) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x59f9002c0b45f9782cf019f67ac0030000), (unpackWindows 9 3 5 0x6f7b2ef602ef6c96f6c2ed802b00028000), c253t⟩
theorem c253tll_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tll.values = true := by
  decide +kernel
theorem c253tlr_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tlr.values = true := by
  decide +kernel
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94345109) c253tll c253tlr (by decide +kernel) c253tll_closed c253tlr_closed
theorem c253trl_closed : every (GhostNGram.checkLocal c253M c253S 2) c253trl.values = true := by
  decide +kernel
theorem c253trr_closed : every (GhostNGram.checkLocal c253M c253S 2) c253trr.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 2) c253tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25193002622) c253trl c253trr (by decide +kernel) c253trl_closed c253trr_closed
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 2) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3764807362749) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 4046053217
noncomputable def c254tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbaaed9b66a0aabb66d9a872aed9b66a1ca7366d9a8000ad9b66a0aa7366d9a8ba9cd9b66a1cab820d9a8ba9c08366a0aab820d9a82a9c08366a000000001800000d9b4600002820d9a8729c08366a2eab820d9a8
noncomputable def c254tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15506cdb754e500106dd55d40041b755754db3bb9015536ceee54e54db3bb901540041b554e541b3bb955d40042ee405541b3bb90154001aa840004da3281000106cda540004db369553940042ee557541b3bb9
noncomputable def c254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c254tll c254tlr
noncomputable def c254trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2aae0835539ca7020d54eba9c083553aeab8000842ba9c0002109cab80008422a9c0835538aaa800081a000a0001438002b66d50e55d536cdb7557541b36dd015536cdb754e54db36dd2a900000c09ca70000842
noncomputable def c254trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x55d536cdcdc0554db3737539536cdcdd4e541b373755d40041cdc05541b373755d506cdcdc055000040372aed9b553aeabb66d54eba9cd9b553aeab820d54e2a9cd9b5539ca7366d54e2aaed9b55394e50010737
noncomputable def c254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1970184181070) c254trl c254trr
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1435930146525) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26d9c1b30020d9b41068000), (unpackWindows 11 3 5 0x1755dcab9557ba9ce538aa72aea539402a80028000), c254t⟩
theorem c254tll_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tll.values = true := by
  decide +kernel
theorem c254tlr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tlr.values = true := by
  decide +kernel
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c254tll c254tlr (by decide +kernel) c254tll_closed c254tlr_closed
theorem c254trl_closed : every (GhostNGram.checkLocal c254M c254S 2) c254trl.values = true := by
  decide +kernel
theorem c254trr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254trr.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 2) c254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1970184181070) c254trl c254trr (by decide +kernel) c254trl_closed c254trr_closed
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 2) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1435930146525) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 5326053217
noncomputable def c255tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x154001b684002c9fdca90001778ca05506024fec00000000ca0400049f7795fe54093fb00b95024fec0ce54093fb00002824fba8000000006000003eef1800154093fb021f5024fec0
noncomputable def c255tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20c80006dd101540049fb72a80006dd1faa127f7ec4aa80006dd1faa0001b74550fc9fdca92aa127f7ec7f9cc9fdca92e7327f72a739cc9fdca987f327f72a72a849fdfb1
noncomputable def c255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24907865257) c255tll c255tlr
noncomputable def c255trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2e72093d5db39c824f57664360002468aad800091a5436000246805c824f576000a000143950a000030264280000c0a0c800127edcaa00049fb7ea800127ed2a900000c08002beef50e
noncomputable def c255trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20c80000a4b2aa0093d97f2a80000a4b5418004a0fc05549f783ffaa0000292f395001283ffe54004a0fc055000040387f2093d5d950f824f5762e54004a0fe1f5001283f
noncomputable def c255tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4371339605366) c255trl c255trr
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732291999725) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x49f70024fbbc1278000), (unpackWindows 18 3 5 0x150fc3f9fe739ce4b9c80b98321f5432a8155054190fabf95672a2e5402a80028000), c255t⟩
theorem c255tll_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tll.values = true := by
  decide +kernel
theorem c255tlr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tlr.values = true := by
  decide +kernel
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24907865257) c255tll c255tlr (by decide +kernel) c255tll_closed c255tlr_closed
theorem c255trl_closed : every (GhostNGram.checkLocal c255M c255S 2) c255trl.values = true := by
  decide +kernel
theorem c255trr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255trr.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 2) c255tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4371339605366) c255trl c255trr (by decide +kernel) c255trl_closed c255trr_closed
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 2) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732291999725) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 7886053217
noncomputable def c256tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03d033f4c031003c40ff10c3c003f0000c033300fcc00ff0
noncomputable def c256tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f3cc0cf3333cc3cf0cf383fcec000b30020c038c003
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c256t⟩
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tl.values = true := by
  decide +kernel
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tr.values = true := by
  decide +kernel
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 2) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 10446053217
noncomputable def c257tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf4c03d00fc4cf31003c40ff1330c40ff0300c430f0000c000f00f3c0c331
noncomputable def c257tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3302ccc0b3c02c30083c02c0c0b00020c008cf3d330f4c33d00ff73002
noncomputable def c257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c257tll c257tlr
noncomputable def c257trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3383cce0c03b0fc2cff083c0ec0f0b0cc2cf30b00c20fc0b3f02cc30b33c2
noncomputable def c257trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3cc0cf30c3ccf0f3333ccf033003ccc030ff38c00330c0ccc0f
noncomputable def c257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c257trl c257trr
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200450) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c257t⟩
theorem c257tll_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tll.values = true := by
  decide +kernel
theorem c257tlr_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tlr.values = true := by
  decide +kernel
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c257tll c257tlr (by decide +kernel) c257tll_closed c257tlr_closed
theorem c257trl_closed : every (GhostNGram.checkLocal c257M c257S 2) c257trl.values = true := by
  decide +kernel
theorem c257trr_closed : every (GhostNGram.checkLocal c257M c257S 2) c257trr.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c257trl c257trr (by decide +kernel) c257trl_closed c257trr_closed
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 2) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200450) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 16846053217
noncomputable def c258tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff4cffd00ff40ff1300f4c3fd300c43ff0cffc330f0000c030f003fc000f1
noncomputable def c258tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3ff33ffcc03fcff38c003303fc33ceccf3b300ecc008300ecc3383fce
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c258t⟩
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tl.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tr.values = true := by
  decide +kernel
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 2) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 20686053217
noncomputable def c259tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff400f103fc4c03d03fc03ff0000c030f00cfc0c031
noncomputable def c259tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff3000cc0ff30ffc33cec000b30020c0383fce
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c259t⟩
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 2) c259tl.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 2) c259tr.values = true := by
  decide +kernel
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 2) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 23246053217
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30c2c000b300203cf4c03d00cf403fd00fc4c031003c40cf0000c030f003fc00ff1
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff333fcc3ff33cfcc03f30cfcc0ff0ff383cce0cf38300e0cf083fc20c338c003
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 2) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 2) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 2) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 24526053217
noncomputable def c261tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x318e0006dd1de38001b74400049f77950000000ca040005de32810154001b68718c024fbf0c6f0093efc0002824fba8000000006000003eef1802e30093efc37bc024fbf0
noncomputable def c261tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2800050e000afbbd438aa40000302c6380049fb778e00127edc7280000c0b1bdc9f7de1def727df784b8dc9f7de12e3127df78718c49f7de1c63727df78405500127ed
noncomputable def c261tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24773623265) c261tll c261tlr
noncomputable def c261trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb8d8251c2bc63609470af7bd824f55ec636093d57b1bd824f55e0154000100f7bc0012e46017127df91b18c0012e46c7360002468b8c024fe36c6f0004b918b8d824f55e
noncomputable def c261trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2e3009471cf18c0251c73de38000292cb8e024f6df017127b71cf18e00128bf015527de2ff1b500128bfdef609470ac002bef1c2bded4004a2ff18e0000a4b
noncomputable def c261tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3418125311019) c261trl c261trr
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733768321306) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x49f70024fbbc1278000), (unpackWindows 14 3 5 0x378e631cdef78def18d971bdef18de318c1718017002a80028000), c261t⟩
theorem c261tll_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tll.values = true := by
  decide +kernel
theorem c261tlr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tlr.values = true := by
  decide +kernel
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24773623265) c261tll c261tlr (by decide +kernel) c261tll_closed c261tlr_closed
theorem c261trl_closed : every (GhostNGram.checkLocal c261M c261S 2) c261trl.values = true := by
  decide +kernel
theorem c261trr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261trr.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3418125311019) c261trl c261trr (by decide +kernel) c261trl_closed c261trr_closed
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 2) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733768321306) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 206061217
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03b003300b03d0008c0ef3c70f133c703100c003103c403d
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 206069217
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300e3000c0cc2cc00830c20f308c03d00cf40331000c0c031003c70002
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 2) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 206077217
noncomputable def c264tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x803dc0f40f100c0031c0c70f1
noncomputable def c264tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30c003003b00e303b003
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c264t⟩
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tl.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 1) c264tr.values = true := by
  decide +kernel
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 20686597217
noncomputable def c265tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc3cf00fc30f000c0c3003c0cf0
noncomputable def c265tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x334ff1ffc43f1ffc00f1c3c73f1
noncomputable def c265tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c265tll c265tlr
noncomputable def c265trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf338c0e333bfcd0f373cd3f34032
noncomputable def c265trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03fff3b00300fc0ff
noncomputable def c265tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c265trl c265trr
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c265t⟩
theorem c265tll_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tll.values = true := by
  decide +kernel
theorem c265tlr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tlr.values = true := by
  decide +kernel
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c265tll c265tlr (by decide +kernel) c265tll_closed c265tlr_closed
theorem c265trl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265trl.values = true := by
  decide +kernel
theorem c265trr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265trr.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c265trl c265trr (by decide +kernel) c265trl_closed c265trr_closed
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 206613217
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcf10f3c73cf1333c40cf1c33c7ccf1003c4c330f0cc00330000c03030c0cc300f1
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3030fc0c30000cf30efcc38c0030cc3b000e0c03800320033700cdc00cb330e
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 2) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 206621237
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4f31fcc40f1f03033100c303030c3331
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003f3c8c0ef038032f3c40cdc334cf2
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 206621257
noncomputable def c268tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5ada139d8016a39ce760b9aced09d8016b69da702afa80039d8016a01ce76005a8e769c0016b09da701883800018000000000601453800018066ea000143005ace769c0
noncomputable def c268tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x169da056aa28003b1d00013b420577550076815000139da054000000328100016840a0405aced39d8016b39ce76005ada739d8dd540000a040004ed0281
noncomputable def c268tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24363088344) c268tll c268tlr
noncomputable def c268trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ced3b55000b09da194002ce73b55000a39ced54002c273b55000b69ced54acdced0b55dd5e01ced54002c2d0cb1015801db6859ba8ed07a966ea39da0f405cda13b55
noncomputable def c268trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2b36000eb680560000403000b09dab08002ce76ac2000b69dab0b7578076ac20173685ab08002800060eaa8a0000e08ac40000382000b3b42b080028e76ac2
noncomputable def c268tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23179913325) c268trl c268trr
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 739808131869) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xb4ed39da13b0e76b42c01da769da739ce709cc739da1300e73b400018000), (unpackWindows 10 3 5 0xacd80b966ebbabc0566eaa2b1155140028000), c268t⟩
theorem c268tll_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tll.values = true := by
  decide +kernel
theorem c268tlr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tlr.values = true := by
  decide +kernel
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24363088344) c268tll c268tlr (by decide +kernel) c268tll_closed c268tlr_closed
theorem c268trl_closed : every (GhostNGram.checkLocal c268M c268S 2) c268trl.values = true := by
  decide +kernel
theorem c268trr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268trr.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23179913325) c268trl c268trr (by decide +kernel) c268trl_closed c268trr_closed
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 2) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 739808131869) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 206621277
noncomputable def c269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c30f033331
noncomputable def c269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fcf2303b03203370cd00c8cf2
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c269t⟩
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tl.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tr.values = true := by
  decide +kernel
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 206621297
noncomputable def c270t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fcf2303803203370cd33c80f13cc7f310cc403030c3c0cccc70f1
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c270t⟩
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  decide +kernel
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 206621337
noncomputable def c271tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc300f0c30c30fc0c00c30330c03030cc0c0c030000c30030f00c0f030
noncomputable def c271tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf00c3c0f0f0fc3c03f303fcc0f330ff0c03330fccc3ff30
noncomputable def c271tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64560) c271tllll c271tlllr
noncomputable def c271tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3300c3c033c00cc0030c00c0c030fff0fffc3f3f00cfc0f3f00ffc0000c
noncomputable def c271tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc33330cff030030cc0c303c0ccf030cc0c030330c0cf3030fc0c
noncomputable def c271tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258060) c271tllrl c271tllrr
noncomputable def c271tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c271tlll c271tllr
noncomputable def c271tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cc3cf303ccc0c330f0cc3f3333f0c3fc330f0cfcc300f0c0fc33ff0c
noncomputable def c271tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30c4cc313c0c7f031030c7c0310c0c700313ff300031300c73031
noncomputable def c271tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c271tlrll c271tlrlr
noncomputable def c271tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33103cc73331f0cc433313ccc40331c0cc4fc310f0c73c31ff0c4c331
noncomputable def c271tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x37000dcc3c4f0f1fc3c4c0f1f03c400f133cc7cf31c03c430f1
noncomputable def c271tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200497) c271tlrrl c271tlrrr
noncomputable def c271tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248881) c271tlrl c271tlrr
noncomputable def c271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62220) c271tll c271tlr
noncomputable def c271trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc0dff0343c0d33037cc0dcf037f00d03037300df0034300d3c0370c0d
noncomputable def c271trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c343f0d03c370f0d33c37330d3cc37c30dc0c34c30d0cc37f30d
noncomputable def c271trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c271trlll c271trllr
noncomputable def c271trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ccd0f337f0cdcc334f0cd03334c0cdf033400cd3fc37ff0dc033430cd
noncomputable def c271trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff373fcdfcf340fcdc3f3433cdccf3403cd3f337fccdc0f34f3cd
noncomputable def c271trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c271trlrl c271trlrr
noncomputable def c271trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212749) c271trll c271trlr
noncomputable def c271trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303320ccc8fc320f0cb3c32ff0c8f032fc0c83032fff370032cc0cb0c32
noncomputable def c271trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3cbf0f2c03c830f2cc3cb3f323fccb0f323cccbf3320fccbff32
noncomputable def c271trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c271trrll c271trrlr
noncomputable def c271trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3300e3c03b3ff2c3fc83ff20c03b03f20cfc8fcf20f3cb3cf2ff3cb33f2
noncomputable def c271trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c0fcf03f300cc303f0c0cc003f000cfc0e0f03b3c0eff038cc03
noncomputable def c271trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258062) c271trrrl c271trrrr
noncomputable def c271trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199922) c271trrl c271trrr
noncomputable def c271tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c271trl c271trr
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c271t⟩
theorem c271tllll_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tllll.values = true := by
  decide +kernel
theorem c271tlllr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tlllr.values = true := by
  decide +kernel
theorem c271tlll_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64560) c271tllll c271tlllr (by decide +kernel) c271tllll_closed c271tlllr_closed
theorem c271tllrl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tllrl.values = true := by
  decide +kernel
theorem c271tllrr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tllrr.values = true := by
  decide +kernel
theorem c271tllr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258060) c271tllrl c271tllrr (by decide +kernel) c271tllrl_closed c271tllrr_closed
theorem c271tll_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c271tlll c271tllr (by decide +kernel) c271tlll_closed c271tllr_closed
theorem c271tlrll_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tlrll.values = true := by
  decide +kernel
theorem c271tlrlr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tlrlr.values = true := by
  decide +kernel
theorem c271tlrl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c271tlrll c271tlrlr (by decide +kernel) c271tlrll_closed c271tlrlr_closed
theorem c271tlrrl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tlrrl.values = true := by
  decide +kernel
theorem c271tlrrr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tlrrr.values = true := by
  decide +kernel
theorem c271tlrr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200497) c271tlrrl c271tlrrr (by decide +kernel) c271tlrrl_closed c271tlrrr_closed
theorem c271tlr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248881) c271tlrl c271tlrr (by decide +kernel) c271tlrl_closed c271tlrr_closed
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62220) c271tll c271tlr (by decide +kernel) c271tll_closed c271tlr_closed
theorem c271trlll_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trlll.values = true := by
  decide +kernel
theorem c271trllr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trllr.values = true := by
  decide +kernel
theorem c271trll_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c271trlll c271trllr (by decide +kernel) c271trlll_closed c271trllr_closed
theorem c271trlrl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trlrl.values = true := by
  decide +kernel
theorem c271trlrr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trlrr.values = true := by
  decide +kernel
theorem c271trlr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c271trlrl c271trlrr (by decide +kernel) c271trlrl_closed c271trlrr_closed
theorem c271trl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212749) c271trll c271trlr (by decide +kernel) c271trll_closed c271trlr_closed
theorem c271trrll_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trrll.values = true := by
  decide +kernel
theorem c271trrlr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trrlr.values = true := by
  decide +kernel
theorem c271trrl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c271trrll c271trrlr (by decide +kernel) c271trrll_closed c271trrlr_closed
theorem c271trrrl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trrrl.values = true := by
  decide +kernel
theorem c271trrrr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trrrr.values = true := by
  decide +kernel
theorem c271trrr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258062) c271trrrl c271trrrr (by decide +kernel) c271trrrl_closed c271trrrr_closed
theorem c271trr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199922) c271trrl c271trrr (by decide +kernel) c271trrl_closed c271trrr_closed
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c271trl c271trr (by decide +kernel) c271trl_closed c271trr_closed
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 2) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 206621377
noncomputable def c272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c30f033331
noncomputable def c272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cc0ef038cf203370cd00cbcf2
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c272t⟩
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tl.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tr.values = true := by
  decide +kernel
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 206621457
noncomputable def c273tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16ae9ce76005ace739d8016b69da700b9ada0e9d8016b074e76005a80769c0016ae9da701883800018000000000601653800018066ea000163005ace769c0
noncomputable def c273tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a76815aaca000ec740004ed0815dd5601da0540004e768150000000ca040005a10281016a3b4e76005aced39d8dd560000a040004ed0281
noncomputable def c273tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24388254168) c273tll c273tlr
noncomputable def c273trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ced3b55000ae9da194002ce73b55000b69ced540028ed3b552b37683ad5405cc1d3b55015801db6859ba8ed072d000aeb432c4002ba73b55
noncomputable def c273trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xacd8003ada0158000100c002ba76ac2000b39dab08002da76ac2000a3b42b08002ced0ac2aaca0000e08ac40000382000a000183805cc1d6ac2
noncomputable def c273tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23154485357) c273trl c273trr
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 739808131869) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xb4ed39d9d3b41d600ed3b4c769da739ce6e9ce0e9ced01da168380018000), (unpackWindows 9 3 5 0x159b0172cdd40566eab2b1155940028000), c273t⟩
theorem c273tll_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tll.values = true := by
  decide +kernel
theorem c273tlr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tlr.values = true := by
  decide +kernel
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24388254168) c273tll c273tlr (by decide +kernel) c273tll_closed c273tlr_closed
theorem c273trl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273trl.values = true := by
  decide +kernel
theorem c273trr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273trr.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23154485357) c273trl c273trr (by decide +kernel) c273trl_closed c273trr_closed
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 2) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 739808131869) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 206621477
noncomputable def c274tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16ae9ce76005ada769c02e6a3b3a76005ad9d39d866ea000163005aba769c0000000006018838000180aace000060005ace769c0
noncomputable def c274tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xdd56000ec740004e76815000169da054ac40003b1d00016840a040004ed0281016b69ce76005aced39d80000000ca040004ed0815
noncomputable def c274tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24375671256) c274tll c274tlr
noncomputable def c274trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x159675a1b4002da73b55000b3b4ed54002ba768650173674ed54002ba73b5566ea01d9cb4002bad0cb12b363b3ad54002ce73b55
noncomputable def c274trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x560000403000b39dab08002da76ac22b36000eb6805cd9d6ac2dd560000e08002800060e000b3b42b08002ba76ac2
noncomputable def c274tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 739808117634) c274trl c274trr
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23085936033) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x2d3b4e7674ed675803b4ed3b4e739cdd39d9d39da03b380018000), (unpackWindows 8 3 5 0x2b3602e59ba80acdd5656200028000), c274t⟩
theorem c274tll_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tll.values = true := by
  decide +kernel
theorem c274tlr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tlr.values = true := by
  decide +kernel
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24375671256) c274tll c274tlr (by decide +kernel) c274tll_closed c274tlr_closed
theorem c274trl_closed : every (GhostNGram.checkLocal c274M c274S 2) c274trl.values = true := by
  decide +kernel
theorem c274trr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274trr.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 2) c274tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 739808117634) c274trl c274trr (by decide +kernel) c274trl_closed c274trr_closed
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 2) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23085936033) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 206621497
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c0c30f0f3331
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc0ec00ccf2c334032c0cbcf2
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 2766629217
noncomputable def c276tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13fc3ff000c4cf000c0c30f0c3cf0
noncomputable def c276tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcb3cd3f34ccd00340cdc3343cd
noncomputable def c276tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c276tll c276tlr
noncomputable def c276trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc38c0e0c38f3230c8332ccc800e
noncomputable def c276trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c00f033c0c30f38003c00c3c3
noncomputable def c276tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c276trl c276trr
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c276t⟩
theorem c276tll_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tll.values = true := by
  decide +kernel
theorem c276tlr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tlr.values = true := by
  decide +kernel
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c276tll c276tlr (by decide +kernel) c276tll_closed c276tlr_closed
theorem c276trl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276trl.values = true := by
  decide +kernel
theorem c276trr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276trr.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c276trl c276trr (by decide +kernel) c276trl_closed c276trr_closed
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 4046629217
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3323f340320f340cdc3373cd03c4ff0ffc0cf000c0c30f3c30f1
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0f0f003030c00f0f3b30e0338c0e3cc800e0c38003
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 5326629217
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3323f340320f340cdc3373cd03c4ff0ffc0cf000c0c30f3c30f1
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf0f0f003030c00f0f3b30e0338c0e3cc800e0c38003
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 7886629217
noncomputable def c279tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c00f30c3cc00330000c300300c0c30330
noncomputable def c279tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c4fff0003c43ff00cfc333f03cfc33ff0
noncomputable def c279tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209136) c279tlll c279tllr
noncomputable def c279tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f3403cdc0f3400cd033c70cf1333c700cd
noncomputable def c279tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ccb003200ccb3fcdc3f34cfcd0ff340032
noncomputable def c279tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c279tlrl c279tlrr
noncomputable def c279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c279tll c279tlr
noncomputable def c279trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03b000e0c0383f3203ccb0f3233ccb3f32
noncomputable def c279trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc033b3f0e00338cf0eccc380f0ec3c383f0e
noncomputable def c279trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c279trll c279trlr
noncomputable def c279trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3c00cf00f3ccfc303f0f0fc30003f03c33030c03c30000f03ce03f3b0fce3000cc3c3
noncomputable def c279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c279trl c279trr
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 5 3 2 0x330ccc00), c279t⟩
theorem c279tlll_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tlll.values = true := by
  decide +kernel
theorem c279tllr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tllr.values = true := by
  decide +kernel
theorem c279tll_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209136) c279tlll c279tllr (by decide +kernel) c279tlll_closed c279tllr_closed
theorem c279tlrl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tlrl.values = true := by
  decide +kernel
theorem c279tlrr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tlrr.values = true := by
  decide +kernel
theorem c279tlr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c279tlrl c279tlrr (by decide +kernel) c279tlrl_closed c279tlrr_closed
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c279tll c279tlr (by decide +kernel) c279tll_closed c279tlr_closed
theorem c279trll_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trll.values = true := by
  decide +kernel
theorem c279trlr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trlr.values = true := by
  decide +kernel
theorem c279trl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c279trll c279trlr (by decide +kernel) c279trll_closed c279trlr_closed
theorem c279trr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279trr.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c279trl c279trr (by decide +kernel) c279trl_closed c279trr_closed
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 2) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 10446629217
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30323f340320f340cdc3373cd03c4ff0ffc0cf000c0c30f3c30f1
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf003c0cf030c003c00c3c3033830ecc3800eccc8f3230383ce
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 15566629217
noncomputable def c281tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ff030c40f133c3cf000c0c30f0c0ff0
noncomputable def c281tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8fcdff34032f3343cd03370cd33373cd
noncomputable def c281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c281tll c281tlr
noncomputable def c281trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3830ecc38f0e003b00eccc8f32fcc8c0e
noncomputable def c281trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3c300fc0ff030f0c30f38003c00c3c3
noncomputable def c281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c281trl c281trr
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c281t⟩
theorem c281tll_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tll.values = true := by
  decide +kernel
theorem c281tlr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tlr.values = true := by
  decide +kernel
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c281tll c281tlr (by decide +kernel) c281tll_closed c281tlr_closed
theorem c281trl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281trl.values = true := by
  decide +kernel
theorem c281trr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281trr.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c281trl c281trr (by decide +kernel) c281trl_closed c281trr_closed
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 16846629217
noncomputable def c282tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13fc3ff003c4cf000c0c30f0c3cf0
noncomputable def c282tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333200c8c320ccb3cdc334ccd0f34fcd
noncomputable def c282tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c282tll c282tlr
noncomputable def c282trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333383ce3f3b30e0038c0e0c380ce
noncomputable def c282trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff03f030c3c300fc0ff
noncomputable def c282tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c282trl c282trr
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c282t⟩
theorem c282tll_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tll.values = true := by
  decide +kernel
theorem c282tlr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tlr.values = true := by
  decide +kernel
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c282tll c282tlr (by decide +kernel) c282tll_closed c282tlr_closed
theorem c282trl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282trl.values = true := by
  decide +kernel
theorem c282trr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282trr.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c282trl c282trr (by decide +kernel) c282trl_closed c282trr_closed
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 18126629217
noncomputable def c283tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd0f340f1c3c40cdf3c0ff000c0c3033c3ff0
noncomputable def c283tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3038f32fcc800ec0c83323f37fcd00cb332
noncomputable def c283tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c283tll c283tlr
noncomputable def c283trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3c30f003300fc0303383cecc38f0efc38003
noncomputable def c283trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ffcf0c03f30fccff
noncomputable def c283tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c283trl c283trr
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c283t⟩
theorem c283tll_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tll.values = true := by
  decide +kernel
theorem c283tlr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tlr.values = true := by
  decide +kernel
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c283tll c283tlr (by decide +kernel) c283tll_closed c283tlr_closed
theorem c283trl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283trl.values = true := by
  decide +kernel
theorem c283trr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283trr.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c283trl c283trr (by decide +kernel) c283trl_closed c283trr_closed
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 20686629217
noncomputable def c284tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1cfc0ff0ffc0cf0f3c00f000c0c30c3c03f0
noncomputable def c284tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccb3323f37fcd00cb0cd0f37ff1cfc4ff103373cd
noncomputable def c284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c284tll c284tlr
noncomputable def c284trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf38fce0338ccef33b30e3c38c0efcc800e0c3bf0e
noncomputable def c284trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc0ffc3fc3c3cf0c0c3000f003c30c03f
noncomputable def c284tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c284trl c284trr
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c284t⟩
theorem c284tll_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tll.values = true := by
  decide +kernel
theorem c284tlr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tlr.values = true := by
  decide +kernel
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c284tll c284tlr (by decide +kernel) c284tll_closed c284tlr_closed
theorem c284trl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284trl.values = true := by
  decide +kernel
theorem c284trr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284trr.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c284trl c284trr (by decide +kernel) c284trl_closed c284trr_closed
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 21966629217
noncomputable def c285tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc73f1c3c4cf1f3c4ff0ffc0cf000c0c30f3c00f1
noncomputable def c285tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf3200c8332cccb3cd3f370cdffc40cd0f37fcd
noncomputable def c285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c285tll c285tlr
noncomputable def c285trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3bfce333bcce0f38f0efc3830e303bc0ecc380ce
noncomputable def c285trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff0f0f3c3c00c0c3c30c03f
noncomputable def c285tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c285trl c285trr
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c285t⟩
theorem c285tll_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tll.values = true := by
  decide +kernel
theorem c285tlr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tlr.values = true := by
  decide +kernel
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c285tll c285tlr (by decide +kernel) c285tll_closed c285tlr_closed
theorem c285trl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285trl.values = true := by
  decide +kernel
theorem c285trr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285trr.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c285trl c285trr (by decide +kernel) c285trl_closed c285trr_closed
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 24526629217
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc80320ccb3cdc3343cd3f370f1ffc00f1f3c003030c0cf03fc00cd
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff0f0c0c3c30f3c3000c0ce0f3830e0038c0ecc3b003
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 206637237
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334cf1f3c40cd30300f100c303030c30f1
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030c0f3033c0fc0e03cb0f2303b003
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 206637277
noncomputable def c288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c303cc0cc0e03cb0f2c00c03203370cd03c403030c0c0cc3c7032
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c288t⟩
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  decide +kernel
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 206637297
noncomputable def c289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c0f30330380f2c3cb003c3370f10334c0c00c0c3003c4032
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c289t⟩
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  decide +kernel
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 206637337
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f10c3c730f1303c400f1c03c7c0f1c0030303000030c030000c30030f00c0300c
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c303c0c0cc303f000ff00e3000c0303cc03b00f20c03b00320033700cd003c8f00e
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 2) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 2) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 206637357
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb00d03370cd03c70f100c0c30303000d
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03300c303cc0c00303cb0f2303b003
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 206637377
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf203370cd00c80f100c0c3030330f1
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c303cc0c003003b00e303b003
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 206637497
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303203370cd00c80f100c0c3030f30f1
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0fc03c3c8c0ec00c303
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 206637557
noncomputable def c294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf030c0f30330380f2c3cb003c3370f10334c3c00c0c3003c4032
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c294t⟩
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  decide +kernel
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 24526677217
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcec3380320038c0ec3c40fd00c0c3003c70fd
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03f30fc0ff0f0f3c3c00c0c3c30cfc3
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c296M : Machine 4 := unpackMachine4 4046693217
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff10ffc73ff133fc40ff1c3fc7cff1003c4c3f0f0fc003f0000c03030c0fc300f1
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033fc0cf0000cf3cefcf38c0030cf3b000e0c0380032003f700fdc00cb33ce
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 2) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 5326693217
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff10ffc73ff133fc40ff1c3fc7cff1003c4c3f0f0fc003f0000c03030c0fc300f1
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033fc0cf3000ff3ce0000f000fccf38300e0cf380032003f700fdc00c8f3ce
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 2) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 16846693217
noncomputable def c298tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc73ff133fc40ff1c3fc7cff1003c4c3f0f0fc003f0000c03030c0fc300f1
noncomputable def c298tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fff03fff3ceccf38f3ce3000c300ecc03b00fdfffc400fdc00c833ce
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c298t⟩
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tl.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tr.values = true := by
  decide +kernel
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 21966693217
noncomputable def c299tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f1f0fc000f1c03c703f0000c0303000fc0c3f0
noncomputable def c299tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff1c3fc4cff1f3fc7f3f10cfc733f13cfc40ff1
noncomputable def c299tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c299tll c299tlr
noncomputable def c299trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ce0c03bf00e3c33b00fd3ffc7fff1003f70032
noncomputable def c299trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03ffc03f303fcc003ccf38f3cefcf3bc003
noncomputable def c299tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c299trl c299trr
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c299t⟩
theorem c299tll_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tll.values = true := by
  decide +kernel
theorem c299tlr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tlr.values = true := by
  decide +kernel
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c299tll c299tlr (by decide +kernel) c299tll_closed c299tlr_closed
theorem c299trl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trl.values = true := by
  decide +kernel
theorem c299trr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299trr.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c299trl c299trr (by decide +kernel) c299trl_closed c299trr_closed
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 2) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 24526693217
noncomputable def c300tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff1f0fc000f1c03c703f0000c0303000fc0c3f0
noncomputable def c300tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x32fffc400fdc03f73ff133fc7cff10ffc4fff1
noncomputable def c300tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200689) c300tll c300tlr
noncomputable def c300trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf38f3cefcf3bc0cec0038300e3033833ce
noncomputable def c300trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0fffcf0f003f303ff33c33030fc0c30cf0cf3c3
noncomputable def c300tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49155) c300trl c300trr
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c300t⟩
theorem c300tll_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tll.values = true := by
  decide +kernel
theorem c300tlr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tlr.values = true := by
  decide +kernel
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200689) c300tll c300tlr (by decide +kernel) c300tll_closed c300tlr_closed
theorem c300trl_closed : every (GhostNGram.checkLocal c300M c300S 2) c300trl.values = true := by
  decide +kernel
theorem c300trr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300trr.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49155) c300trl c300trr (by decide +kernel) c300trl_closed c300trr_closed
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 2) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 1486701217
noncomputable def c301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fccec00cc0ec3f4032333bff1cfc4ff1c3c403030c00f10fc40fd
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c301t⟩
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  decide +kernel
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 2766701217
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdc3f4cfd00f4ff1ffc40fd0fc40f1c3c7c3000c0c3000c73f1
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc00cfceff3b00f3338c32303bffdcff4ffd00cbcce
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 4046701217
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03fccec00cc0ec3f4032333bff1cfc4ff1c3c403030c00f10fc40fd
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 5326701217
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc70f100c0c3003c43f1
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c003c00cccec3f4032303bcce
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 7886701217
noncomputable def c305tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xacbcaf000000003281000b2632f0005cc98cbc0000b7932f0005c818cbc0000ac632f00aad800cbc0000000006014838000180000a0632f0005cb18cbc0
noncomputable def c305tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x154065dfb4aa40000382015401d7684002b2efca9000ac65df9400049977950001795de5400032ef7950000cbbca040004aef2810000c65de54aa40003a9d
noncomputable def c305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98497153) c305tll c305tlr
noncomputable def c305trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x56e0000183c058019793f000b795e0f8aad80038560154000100c05cb19783e000b265e0f805c819783e000acbbe0f8002819783e000ac65e0f805cc99783e
noncomputable def c305trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2e61793197c05832f265f0161263197cb98498c65f0161793197cb98018c65f0160c63197cb98000c65f0161265e4fc058000c65f0160063197cb98318c65f
noncomputable def c305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23674321215) c305trl c305trr
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5e57932ec65c0cbb2f265df79324c6318c031800300018000), (unpackWindows 6 3 5 0xaad80b9015455200028000), c305t⟩
theorem c305tll_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tll.values = true := by
  decide +kernel
theorem c305tlr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tlr.values = true := by
  decide +kernel
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98497153) c305tll c305tlr (by decide +kernel) c305tll_closed c305tlr_closed
theorem c305trl_closed : every (GhostNGram.checkLocal c305M c305S 2) c305trl.values = true := by
  decide +kernel
theorem c305trr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305trr.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 2) c305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23674321215) c305trl c305trr (by decide +kernel) c305trl_closed c305trr_closed
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 2) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 10446701217
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff4cfdf3f40fd3fc7ff1c3f43f103c70f1f3c003030c3c30ffc33f1
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f00fc33ffcef338fcec00cc0e3ccbf3230c8ffdfff4032f0c8cce
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 11726701217
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdcfc4ff1ffc70f100c0c3003c43f1
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fc00cc03f00ccce00cb032303bcce
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 14286701217
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ffccec00cc0ec3f4032333bff1cfc4ff1c3c403030c00f10fc40fd
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 15566701217
noncomputable def c309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdc3f4cfd30f4ff1ffc40fd0fc40f1c3c7c3000c0c3030c73f1
noncomputable def c309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc00cfceff3b03f333bc32303bffdcff4ffd00cbcce
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c309t⟩
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tl.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 1) c309tr.values = true := by
  decide +kernel
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 16846701217
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdc3f7ff103f4cfdcfc70f10fc7c3000c0c3003c4ff1
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff0033f3bfcec0fcc0e33380323ff7ffd30cbcce
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 18126701217
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdcfc4ff1ffc70f100c0c3003c43f1
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff003300ccce00cb032303bcce
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 20686701217
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd3fc43f1cfc7ff103c4ff0ffc0cf000c0c30f3c30f1
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff0033f3bfcec0fcc0e333bffdcff4ffd00cbcce
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 21966701217
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1f3c43f1cfc70f100c0c3003c4cf1
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bccec00cc0e03f70fd00cbc0e
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 24526701217
noncomputable def c314tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4ff1ffc40fdc3c43f100c0c3003c73f1
noncomputable def c314tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc00ccc3f30fccec038c0e3338003
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c314t⟩
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tl.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tr.values = true := by
  decide +kernel
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 206709237
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fff2303b3f200c83f23fc80fd03c70f1333003030c300cf3330fd
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 206709277
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f7ccc00c0c3033300f1
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cc0e000fff20fcb3f23fcb00e
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 206709377
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80fdc3f4032f3300f100c0c3033330f1
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30c003c00c0c30c3b30e3fc800e3038f0e
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 206709477
noncomputable def c318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00cc0ef038ff20fcb3f2ffcb0fdc3c40fdf3f003030c0cfc03c4032
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c318t⟩
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  decide +kernel
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 1486717217
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0cfc3c00c0cec3383c300c80fdc3f40f100c0c30c3c4c0e
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 2766717217
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80fdc3f4cfd00c40f100c0c30f0c30f1
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3cfc3003c3cfc00c3c330380cec33b3c3
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 4046717217
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0cfc3c00c0cec3383c300c80fdc3f40f100c0c30c3c4c0e
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 5326717217
noncomputable def c322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c33f0f003c3380030f0cc0ec3f4032c3c403030c00f103f40ce
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c322t⟩
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  decide +kernel
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 7886717217
noncomputable def c323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbcf103f70fd03c70f100c303030c0cf1
noncomputable def c323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0cfc3ff0f003f0380cec3383c3
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c323t⟩
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tl.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tr.values = true := by
  decide +kernel
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 10446717217
noncomputable def c324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c33f0f003033b0ce0f0f032c3f4032c3c403030c00f103f4c0e
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c324t⟩
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  decide +kernel
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 11726717217
noncomputable def c325t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c33f0f003c3380030f0cc0ec3f4032c3c403030c00f103f40ce
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c325t⟩
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  decide +kernel
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 14286717217
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0cfc3c00c0cec3383c300c80fdc3f40f100c0c30c3c4c0e
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 15566717217
noncomputable def c327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcbc32c3f4cfdf3f40f1c3c7c3000c0c3030c40fd
noncomputable def c327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff00fc3ffcfff3c33f0f003033b0ce0f0ffc3
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c327t⟩
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tl.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tr.values = true := by
  decide +kernel
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 16846717217
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32303b0fd33f403203c70f100c0c30f0c00fd
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc03fc0fc3ff0f0f3c3c338ccec00cfc3
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 18126717217
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cb0fd00cb0f100c0c3003c40fd
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c33f0cc03033b0cec00c3c3
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 20686717217
noncomputable def c330tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f0cc3c003f0c0fc300f0000c03030003c030f0
noncomputable def c330tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10ffc33ff03ffc30ff0ccfc0f3f003fc0cff0
noncomputable def c330tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c330tlll c330tllr
noncomputable def c330tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfd33fc43ff1cffc40ff100fc703f130fc70ff1
noncomputable def c330tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003233ff43ffdcfff40ffd00ff703fd30ff70ffd
noncomputable def c330tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c330tlrl c330tlrr
noncomputable def c330tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c330tll c330tlr
noncomputable def c330trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333cec0f38c3ce0cf3b30ce0033b00ce0c33803ce
noncomputable def c330trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303c33ff38c00300f0c3fce03f3b0fce33f3b3fce
noncomputable def c330trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c330trll c330trlr
noncomputable def c330trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ff000fcc03f003fc3fc303f0f0fc333f0f3fc3
noncomputable def c330trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfff03fff0fff33ffcc3fff03fc03ffc0fffc3ff
noncomputable def c330trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49407) c330trrl c330trrr
noncomputable def c330tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50115) c330trl c330trr
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c330t⟩
theorem c330tlll_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tlll.values = true := by
  decide +kernel
theorem c330tllr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tllr.values = true := by
  decide +kernel
theorem c330tll_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c330tlll c330tllr (by decide +kernel) c330tlll_closed c330tllr_closed
theorem c330tlrl_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tlrl.values = true := by
  decide +kernel
theorem c330tlrr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tlrr.values = true := by
  decide +kernel
theorem c330tlr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c330tlrl c330tlrr (by decide +kernel) c330tlrl_closed c330tlrr_closed
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c330tll c330tlr (by decide +kernel) c330tll_closed c330tlr_closed
theorem c330trll_closed : every (GhostNGram.checkLocal c330M c330S 2) c330trll.values = true := by
  decide +kernel
theorem c330trlr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330trlr.values = true := by
  decide +kernel
theorem c330trl_closed : every (GhostNGram.checkLocal c330M c330S 2) c330trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c330trll c330trlr (by decide +kernel) c330trll_closed c330trlr_closed
theorem c330trrl_closed : every (GhostNGram.checkLocal c330M c330S 2) c330trrl.values = true := by
  decide +kernel
theorem c330trrr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330trrr.values = true := by
  decide +kernel
theorem c330trr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49407) c330trrl c330trrr (by decide +kernel) c330trrl_closed c330trrr_closed
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 2) c330tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50115) c330trl c330trr (by decide +kernel) c330trl_closed c330trr_closed
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 2) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 21966717217
noncomputable def c331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0cfc3c00c0cec3383c300c80fdc3f40f100c0c30c3c4c0e
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c331t⟩
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  decide +kernel
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 24526717217
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ec3f4032003b0f100c0c3003c40fd
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0f3c33f0c0c3c338003c00f0c3
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 1487365217
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300ff33b003303bff100c8ccecfc70f10fc70f000c00f003c4ff1
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 2767365237
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc403103c70f100300cc00c00f0c3c30cc
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bccec00cc323fc7ff100c8c0e
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 1) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 2767365277
noncomputable def c335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f103330cc00c00f0c3c0031
noncomputable def c335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fcce000f0030038c0effc403230c8cce
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c335t⟩
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tl.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tr.values = true := by
  decide +kernel
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 2767365297
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f103330cc00c00f0c3c0031
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff33b003003cc0effc403230c8cce
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 2767365337
noncomputable def c337tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03330031303c3c0f000333c330003c30330000c0033030cc300f0
noncomputable def c337tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f1c0fc73cf13f3c7fcf1333c7ccf1c03c40cf1c33c43cf1
noncomputable def c337tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c337tll c337tlr
noncomputable def c337trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3b330e0c0cb000e0c03bf3f1000cb33f1f0fc433f13cfc70032
noncomputable def c337trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00ff003cc0033030fc0c33c33bf0cefcc3830cecc3380003
noncomputable def c337tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62222) c337trl c337trr
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c337t⟩
theorem c337tll_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tll.values = true := by
  decide +kernel
theorem c337tlr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tlr.values = true := by
  decide +kernel
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c337tll c337tlr (by decide +kernel) c337tll_closed c337tlr_closed
theorem c337trl_closed : every (GhostNGram.checkLocal c337M c337S 2) c337trl.values = true := by
  decide +kernel
theorem c337trr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337trr.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62222) c337trl c337trr (by decide +kernel) c337trl_closed c337trr_closed
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 2) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 2767365477
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c40f1c3c40fc00c00f0c3c30fc
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bccec00cc323fc7ff100c8c0e
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 2767365497
noncomputable def c339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc703103c70f103f30fc00c00f0c3c0031
noncomputable def c339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303fccec00f00f30c8c0e3fc7ff100c8cce
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c339t⟩
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tl.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tr.values = true := by
  decide +kernel
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 2767365557
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c40f1c3c40fc00c00f0c3c30fc
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bccec00cc323fc7ff100c8c0e
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 2767365597
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff100cb3f1c3c43f13fc70fc00c70f000c00f003f00f1
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f00fcf0cfc3ff0fccec00f0ce30380ce33383c3
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 4047365217
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300ff33b003303bff100c8ccecfc70f10fc70f000c00f003c4ff1
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 5327365217
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03c003c00ccce00c8c0ef338ff10fc73f103c403003c30f0c3c7ff1
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 7887429217
noncomputable def c344tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f130fc000f1333c0c0f0033c003f03ccc0fc300ccc0f030000c030300f0c000f0
noncomputable def c344tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cb00f200cc80c32c30cb0332000c80ccd0f33400cd03fc43ff10c3370032
noncomputable def c344tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c344tll c344tlr
noncomputable def c344trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc030000cc0030cf383cce3f338f3ce0c3383c0e00c38300ec33c8000e03038f0ce
noncomputable def c344trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3333fcccf3033cc30ff0c3fc0cf3303cc00ff003c00c300c0cc3030330fcc0f
noncomputable def c344tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52227) c344trl c344trr
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c344t⟩
theorem c344tll_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tll.values = true := by
  decide +kernel
theorem c344tlr_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tlr.values = true := by
  decide +kernel
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c344tll c344tlr (by decide +kernel) c344tll_closed c344tlr_closed
theorem c344trl_closed : every (GhostNGram.checkLocal c344M c344S 2) c344trl.values = true := by
  decide +kernel
theorem c344trr_closed : every (GhostNGram.checkLocal c344M c344S 2) c344trr.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52227) c344trl c344trr (by decide +kernel) c344trl_closed c344trr_closed
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 2) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 7887437217
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0ccb0032c30c830cd0cfc43ff10f334c3f0303c0ccf03f0c000303c0c00c303ccc000f1
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cccff0c3fc0cff303cc303f003c030f3000cfcce3cf383c0ec33c8300e3c338cc03
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 2) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 2) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 2) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 7887509217
noncomputable def c346tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x4ab0ab800005955b2aa800005dd5b2aa800005955bbaa8000aa00007ca0000b700012aa8000000000018000000955a718000000dd5a71802ab9700012aa8
noncomputable def c346tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x1548000003820155c000f9ba900005002556dd0155c002556dd00000ab65569500000ab775695000000000328100000ab4e3281000009561528100005000f9ba9
noncomputable def c346tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 751559147289840) c346tll c346tlr
noncomputable def c346trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x2ab97000075660000504ab05560155c00012556000b70000756600005955a750e00005dd5a750e000006caad382000006eead382000050000050e0000004aad716
noncomputable def c346trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x2ab8a00000e4b000aa6eead91f0000e00255837000aa00255e43000aa04aad91f000aa00000403016ea0000091f572ea0000091f000aa6caad91f
noncomputable def c346tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 730222747122) c346trl c346trr
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1532014834484098) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 5 0x955bbab775ab65500255dd5b2955b20001204ab06eead6caad04aaddd5a7955a70000700000), (unpackWindows 7 4 5 0x155c2ab97000b72ab8a000aa0000500000), c346t⟩
theorem c346tll_closed : every (GhostNGram.checkLocal c346M c346S 3) c346tll.values = true := by
  decide +kernel
theorem c346tlr_closed : every (GhostNGram.checkLocal c346M c346S 3) c346tlr.values = true := by
  decide +kernel
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 3) c346tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 751559147289840) c346tll c346tlr (by decide +kernel) c346tll_closed c346tlr_closed
theorem c346trl_closed : every (GhostNGram.checkLocal c346M c346S 3) c346trl.values = true := by
  decide +kernel
theorem c346trr_closed : every (GhostNGram.checkLocal c346M c346S 3) c346trr.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 3) c346tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 730222747122) c346trl c346trr (by decide +kernel) c346trl_closed c346trr_closed
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 3) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1532014834484098) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 7887517217
noncomputable def c347tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x74a5cf7db8001d28001f6e00a74a0007db8014a80050c5d20a7595cf5172800020f40c5d2052a03d43174829d6400145ca001590005172801d6400145ca0014a0001db200000000000c0000005cf403000001573d05ca007595cf51728
noncomputable def c347tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x14a50c5dd8100074f5173d94529d3d45cf650007405173d94529d3df6d9290001405173d94529d0145cf6514a7407db64a400050076d9290007407db64a400003d05cf15000000003140400003d00c5010000103177484001d3df6d929
noncomputable def c347tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 183937829165952) c347tll c347tlr
noncomputable def c347trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x7595cf7ca6e01d64001f29b8a7590007ca6e14a74f50c2978001d3d030a5e14a74050c297801590001ca6e74a8000007d4852a03d45d23e74a8145cf7d0800083d05d23e000140000283800055cf40a0e14a80051748f9d2a05173df52
noncomputable def c347trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1d64a5173d47f0052945cf41ddd64a0000147f2a04973d4317c02125cf40c5f2a0480014317c00005173d07729d2973d480cc074a5cf4203329d28001480cc00005173d017005280000200c00004173c803159280000507c014a5173e043
noncomputable def c347tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 184002253671022) c347trl c347trr
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90744069031682) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 6 0x5cf7c001f3d45c05173d05d73d40005173d05173cf50c01430f40c0001c0000), (unpackWindows 12 3 6 0x14a80529d00074a75901d64015929d28074a005280008000140000), c347t⟩
theorem c347tll_closed : every (GhostNGram.checkLocal c347M c347S 2) c347tll.values = true := by
  decide +kernel
theorem c347tlr_closed : every (GhostNGram.checkLocal c347M c347S 2) c347tlr.values = true := by
  decide +kernel
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 2) c347tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 183937829165952) c347tll c347tlr (by decide +kernel) c347tll_closed c347tlr_closed
theorem c347trl_closed : every (GhostNGram.checkLocal c347M c347S 2) c347trl.values = true := by
  decide +kernel
theorem c347trr_closed : every (GhostNGram.checkLocal c347M c347S 2) c347trr.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 2) c347tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 184002253671022) c347trl c347trr (by decide +kernel) c347trl_closed c347trr_closed
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 2) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90744069031682) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 9167365237
noncomputable def c348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4c31f0c40f1c030ccc00c00f0c3c3ccc
noncomputable def c348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cccef33b00300cbc32cfc4ff1ffc4c0e
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c348t⟩
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tl.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tr.values = true := by
  decide +kernel
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 9167365277
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc7c3103c70f13333ccc00c00f0c3c0c31
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03fcce000f003c038c0effc4032f0c8cce
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 9167365297
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7c3103c70f13333ccc00c00f0c3c0c31
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bccec00fc323fc7ff100c8c0e
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 9167365337
noncomputable def c351tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcc3c0c4fccc0fc30f0cc3cf30cff003030ccf0000c0c0f030fc0330c
noncomputable def c351tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcccb0f32c30cbfc32c0cc83ff1c00c800f13ccc4ff310cfc7f032
noncomputable def c351tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c351tll c351tlr
noncomputable def c351trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcce3cf383c0efffc8300e3c33b03f2fcfcb0cf2c03cbf0f2ff3cb0ff2
noncomputable def c351trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f3fcfcff3c3fc0cff333fc00ff303cc3033000ccc0333c0fc30f
noncomputable def c351tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c351trl c351trr
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261938) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c351t⟩
theorem c351tll_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tll.values = true := by
  decide +kernel
theorem c351tlr_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tlr.values = true := by
  decide +kernel
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c351tll c351tlr (by decide +kernel) c351tll_closed c351tlr_closed
theorem c351trl_closed : every (GhostNGram.checkLocal c351M c351S 2) c351trl.values = true := by
  decide +kernel
theorem c351trr_closed : every (GhostNGram.checkLocal c351M c351S 2) c351trr.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c351trl c351trr (by decide +kernel) c351trl_closed c351trr_closed
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 2) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261938) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 9167365377
noncomputable def c352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc4032cfc70f10fc4ff1f0c7ccc30c70f000c00f033300f1
noncomputable def c352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3c03f003f338003030cf0efc3830e0038c0ecc38cce
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c352t⟩
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tl.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tr.values = true := by
  decide +kernel
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 9167365477
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7c3103c70f133f3cfc00c00f0c3c0c31
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cccef33b003f0c8c0e3fc7ff100cbc0e
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 9167365537
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f103fc43f313c0c43331003c433fc03ff00ff0000c0c0f03c3f03ffc
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3fc00f0ff38c0033033c300e3c338f3f2fc0c8f0f23ffc833ce
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 2) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 9167365577
noncomputable def c355tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c40ffc0fff0f0fc000c0c0f003fc033fc
noncomputable def c355tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3cb0032fc0c833f103cc43f31003c40ff1
noncomputable def c355tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c355tll c355tlr
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f3cc3cf03f3cc0cf3000fc00f00f3c0fce3c33833ce3ffc8f3f203fc83ff20c0383fce
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c355t⟩
theorem c355tll_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tll.values = true := by
  decide +kernel
theorem c355tlr_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tlr.values = true := by
  decide +kernel
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c355tll c355tlr (by decide +kernel) c355tll_closed c355tlr_closed
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 2) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 2) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 10447365237
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c70cc3333ccc003300c00c00f0c3c00cc
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03cc0e333bcce00c8c32cfc4ff1ffc7c32
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 10447365277
noncomputable def c357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff103c70f10fc70cc33330f000c00f00333ccc
noncomputable def c357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c03cccef338003003b00e00c8c32f0c8c0e
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c357t⟩
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tl.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tr.values = true := by
  decide +kernel
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 10447365297
noncomputable def c358tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x32003c403f10cfc400cc000c000f0303c030cc
noncomputable def c358tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00f3000c000f3003c30ce0c0c8f0320c038f0ce
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c358t⟩
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tl.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 2) c358tr.values = true := by
  decide +kernel
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 2) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 10447365337
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0ccb0c323f0cb00320cfc43ff13c0c83ccc00c3030cc333c00030030c0c0f030fc000f1
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cccff0c3fc0cff003ccc0330c0fcc0f3cf38f0ce3f338300ec03cb0cf20f038c003
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 2) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 10447365377
noncomputable def c360tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff100fc433f10f33030cc0333000f130fc0ccf000fc0c0f0000c000f0033c000cc
noncomputable def c360tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cb00f20ccc80332c0cc8f3320f0c80c32c30c83032000cb00323c0c8fc32
noncomputable def c360tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c360tll c360tlr
noncomputable def c360trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc030000cc0030cf383cce3f338f3ce0c3383c0e00c38300ec33c8000e03038f0ce
noncomputable def c360trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3333fcccf3033cc30ff0c3fc0cf3303cc00ff003c00c300c0cc3030330fcc0f
noncomputable def c360tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52227) c360trl c360trr
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c360t⟩
theorem c360tll_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tll.values = true := by
  decide +kernel
theorem c360tlr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tlr.values = true := by
  decide +kernel
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c360tll c360tlr (by decide +kernel) c360tll_closed c360tlr_closed
theorem c360trl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360trl.values = true := by
  decide +kernel
theorem c360trr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360trr.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52227) c360trl c360trr (by decide +kernel) c360trl_closed c360trr_closed
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 2) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 10447365397
noncomputable def c361tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f10cfc43ccc0c3300ccc003c403f030fc0c0f0000c000f0333c000cc
noncomputable def c361tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccc800f23f0cb03320ccc80c32c30c830320ffc700323c0c83c32
noncomputable def c361tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c361tll c361tlr
noncomputable def c361trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3000ccc033f33833ce3cf3830ce3c338300e033cb0cf20f0383cce
noncomputable def c361trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3333fcccff0c3cc0cff033fcc0f00c3fc00f30c0cc00f3303cc30f
noncomputable def c361tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 771) c361trl c361trr
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c361t⟩
theorem c361tll_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tll.values = true := by
  decide +kernel
theorem c361tlr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tlr.values = true := by
  decide +kernel
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c361tll c361tlr (by decide +kernel) c361tll_closed c361tlr_closed
theorem c361trl_closed : every (GhostNGram.checkLocal c361M c361S 2) c361trl.values = true := by
  decide +kernel
theorem c361trr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361trr.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 771) c361trl c361trr (by decide +kernel) c361trl_closed c361trr_closed
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 2) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 10447365477
noncomputable def c362tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc7cfc03c70f103f30fc00c00f0c3c0cfc
noncomputable def c362tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cccef33b003f0c8c0effc403230cbc0e
noncomputable def c362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c362tl c362tr
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c362t⟩
theorem c362tl_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tl.values = true := by
  decide +kernel
theorem c362tr_closed : every (GhostNGram.checkLocal c362M c362S 1) c362tr.values = true := by
  decide +kernel
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c362tl c362tr (by decide +kernel) c362tl_closed c362tr_closed
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 10447365497
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc43f103c70f1cfc70fc33f30f000c00f003f3cfc
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03f003f338003c03cc0ef03800e30cbc32c038cce
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 10447365537
noncomputable def c364tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf10cfc43cfc0c3f00cfc00ff0c3f003fc0ccf0000c0c0f000fc0cff0
noncomputable def c364tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccb00f23cccb0f320fcc8fc32c0cc8f0320ffc70032c30c83332
noncomputable def c364tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c364tll c364tlr
noncomputable def c364trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc0330c0cffce3cf383fce3000cf0ce3f338300ec0fcb0ff20f03833ce
noncomputable def c364trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f3fcfcff333cc3cff0f3cc0cff033fc30ff003fcc0ff3c3ccccf
noncomputable def c364tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52995) c364trl c364trr
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199922) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c364t⟩
theorem c364tll_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tll.values = true := by
  decide +kernel
theorem c364tlr_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tlr.values = true := by
  decide +kernel
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c364tll c364tlr (by decide +kernel) c364tll_closed c364tlr_closed
theorem c364trl_closed : every (GhostNGram.checkLocal c364M c364S 2) c364trl.values = true := by
  decide +kernel
theorem c364trr_closed : every (GhostNGram.checkLocal c364M c364S 2) c364trr.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52995) c364trl c364trr (by decide +kernel) c364trl_closed c364trr_closed
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 2) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199922) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 10447365577
noncomputable def c365tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffc433f103fc400f1033f03cfc00fc400fc03fc0cff0333c00030303c00cf030fc030fc
noncomputable def c365tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0fcb0cf200fc8ff32c3cc83f32c03c8333200ccb03320f0c830323c0cb0c323f0c8f332
noncomputable def c365tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c365tll c365tlr
noncomputable def c365trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3003cc30333c0cc0030ff38ffce3300c33ce3f33803ce3c338300e0f03830ce0f338f3ce
noncomputable def c365trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3f3fc3cf33f3fcccf0333ccccf30f3cc0cff3c3c00cff0c3ccc0ff303cc30f33c3fc0cf
noncomputable def c365tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245775) c365trl c365trr
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200690) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c365t⟩
theorem c365tll_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tll.values = true := by
  decide +kernel
theorem c365tlr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tlr.values = true := by
  decide +kernel
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c365tll c365tlr (by decide +kernel) c365tll_closed c365tlr_closed
theorem c365trl_closed : every (GhostNGram.checkLocal c365M c365S 2) c365trl.values = true := by
  decide +kernel
theorem c365trr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365trr.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245775) c365trl c365trr (by decide +kernel) c365trl_closed c365trr_closed
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 2) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200690) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c366M : Machine 4 := unpackMachine4 10447365597
noncomputable def c366tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x320cfc43ff1003c430fc0f3f003f133fc0ccf030fc0c0f0000c000f0033c000fc
noncomputable def c366tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ff2c33cb03f23fcc80f32c3ccb00f2c0cc83c323f0c80c320c0c8f032c30c8f332
noncomputable def c366tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c366tll c366tlr
noncomputable def c366trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf33c0c03c33300cffce3000cc3033f3380cce0f33830ce0f03800ce3c338f3ce
noncomputable def c366trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cfcf00f3fc3cff033ccf0ff3c3fcccff0c3c030f30c3ccc0ff003c0c0ff303c0f0f
noncomputable def c366tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49167) c366trl c366trr
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c366t⟩
theorem c366tll_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tll.values = true := by
  decide +kernel
theorem c366tlr_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tlr.values = true := by
  decide +kernel
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c366tll c366tlr (by decide +kernel) c366tll_closed c366tlr_closed
theorem c366trl_closed : every (GhostNGram.checkLocal c366M c366S 2) c366trl.values = true := by
  decide +kernel
theorem c366trr_closed : every (GhostNGram.checkLocal c366M c366S 2) c366trr.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 2) c366tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49167) c366trl c366trr (by decide +kernel) c366trl_closed c366trr_closed
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 2) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 11727429217
noncomputable def c367tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc43cf03f3c000f10c3c0f0f0000c000f0303c00cf0
noncomputable def c367tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0380f3233ccbcf32c00c8c03200f3433cd000cbc032
noncomputable def c367tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c367tll c367tlr
noncomputable def c367trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c00c00033000c3003033383cce0033830ce3c338fcce
noncomputable def c367trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf0ff003c0f0f33c3c000f0f00cfc0300f0cc00f
noncomputable def c367tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3075) c367trl c367trr
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0x3c3300), c367t⟩
theorem c367tll_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tll.values = true := by
  decide +kernel
theorem c367tlr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tlr.values = true := by
  decide +kernel
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c367tll c367tlr (by decide +kernel) c367tll_closed c367tlr_closed
theorem c367trl_closed : every (GhostNGram.checkLocal c367M c367S 2) c367trl.values = true := by
  decide +kernel
theorem c367trr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367trr.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 2) c367tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3075) c367trl c367trr (by decide +kernel) c367trl_closed c367trr_closed
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 2) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 11727509217
noncomputable def c368tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc43ff0003c433f0000c0c0f03c3c00ff0
noncomputable def c368tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc803f230fcbc0320cff40ffdc00c8c0f2
noncomputable def c368tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c368tll c368tlr
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f3cc3cf03f3cc0cf0fc0fc00f00f3c33033000cf00303f38300e3c33833ce0ff380f03
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c368t⟩
theorem c368tll_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tll.values = true := by
  decide +kernel
theorem c368tlr_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tlr.values = true := by
  decide +kernel
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c368tll c368tlr (by decide +kernel) c368tll_closed c368tlr_closed
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 2) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 2) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 14287389217
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c3c00f100c0c3003c30f1
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff338003c00cc0ec3340320038cce
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 14287397217
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc70f000c0c3003c00f1
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff33b00300fcc0e03370cd00c8cce
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 14287469217
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc70f000c0c3003c00f1
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffccec00cc0e03f70fd00c8cce
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 14287477217
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc70f10fc73f103c30f000c0c30f0c00f1
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffccec00f03f00c8c0ec3f4cfdf3f4cce
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 14287501217
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc70f000c0c3003c00f1
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffccec00cc0e03f70fd00c8cce
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 14287517217
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdcfc4ff1ffc40f1c3c40f000c0c30c3c03f1
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03fcf0cfc3ff0fccec00f0ce30380ce33383c3
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 15567365237
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4c3103c70f1c030ccc00c00f0c3c3ccc
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bccec00fc323fc7ff100c8c0e
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 15567365277
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f13333ccc00c00f0c3c0c31
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffcce000f003c038c0effc4032f0c8cce
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 15567365297
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f130c40f1c3c4ccc00c00f0c3c3ccc
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bccec00fc323fc7ff100c8c0e
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 15567365377
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff100cb3f1c3c43f13fc7ccc30c70f000c00f033300f1
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3c0ff003f338003030cf0efc3830e0038c0ecc38cce
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 15567365397
noncomputable def c379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f13fc7cf1c3c4cf10fc7ccc30c70f000c00f033300f1
noncomputable def c379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3fc0fc33fccfcccef338c0e00cbc32f03b003
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c379t⟩
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tl.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tr.values = true := by
  decide +kernel
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 15567365477
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f133f3cfc00c00f0c3c0c31
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bccec00cc0effc4032f0cbc0e
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 15567365497
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7c3103c70f133f3cfc00c00f0c3c0c31
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffccec00f03ff0c8c0e3fc7ff100c8cce
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 16847365237
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c3300f1c3c400c00c00f0c3c00cc
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bccec00cc323fc7ff100c8c0e
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 16847365277
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f103330cc00c00f0c3c00f1
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff338003c00cc0e00c8c320038cce
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 16847365297
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc40cc00c00f0c3c30cc
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ff33b00300fcc0effc403230c8cce
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 16847365377
noncomputable def c385tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x1284a36474d917000001401e47506c01284a1e474d9171439b2800001e45c00014a1e474d9170000528d91d3645c00048e91d423654000052800001df203943940000077c800000024750743000000000000000c0000000247501c30000000074d91d4050015b2800001e45c
noncomputable def c385tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x5000000283800001647501ca0e39b2970000001c0943942000000070215b2970000001c08000000d91d4070248e50e0001df6d4400001400077db290000127508d984e4000001d4070c50100001274d91d421000000000000c5010000007507431404014a20000000702
noncomputable def c385tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1313154983898075244) c385tll c385tlr
noncomputable def c385trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 14 0x4a191d42329980012380007914764a129774d91d3509284a5c01e474d4200529774d91d3508000000d91d41d4a0123941e47508ce8000016474d91d2a0004a191d36474a800056c000791d2a0000001e4750485923943800000141e39439b0001e474a8014a5c01e474d42
noncomputable def c385trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x4a128d91d4178f0123940000073a4c000528d91d4177700001200791d390c000528791d4177701284a1e47505e3d439b2800000171f00014a1e47505c7ce50e5000000080339439b00000729f80005280000008030056ca0000005c7c000528d91d4171f
noncomputable def c385tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 95382633826942) c385trl c385trr
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1530971769358) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 4 6 0x91d3640001e491d42374d91d00791d91d41d3647501e475036474d1e474d91d407000007000000), (unpackWindows 14 4 6 0x4a139439b00015b39439401239400001248e50e00048e01284a50e6ca0056ca00014a000005000000), c385t⟩
theorem c385tll_closed : every (GhostNGram.checkLocal c385M c385S 3) c385tll.values = true := by
  decide +kernel
theorem c385tlr_closed : every (GhostNGram.checkLocal c385M c385S 3) c385tlr.values = true := by
  decide +kernel
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 3) c385tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1313154983898075244) c385tll c385tlr (by decide +kernel) c385tll_closed c385tlr_closed
theorem c385trl_closed : every (GhostNGram.checkLocal c385M c385S 3) c385trl.values = true := by
  decide +kernel
theorem c385trr_closed : every (GhostNGram.checkLocal c385M c385S 3) c385trr.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 3) c385tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 95382633826942) c385trl c385trr (by decide +kernel) c385trl_closed c385trr_closed
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 3) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1530971769358) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 16847365477
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc40fc00c00f0c3c30fc
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffccec00cc0effc403230c8cce
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 16847365497
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc7cfc03c70f103f30fc00c00f0c3c0cfc
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffccec00f03ff0c8c0effc403230c8cce
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 16847365557
noncomputable def c388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc40fc00c00f0c3c30fc
noncomputable def c388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffccec00cc0effc403230c8cce
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c388t⟩
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tl.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tr.values = true := by
  decide +kernel
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 16847365577
noncomputable def c389tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf79a7ee5f700000003281879a7ee5f701069fb97dc6c9a7ee5f725e69fb97dc6dd4001fb53cd90007da02dd4001fb520d90007da0000000006000550007da09364001f6800029fb97dc
noncomputable def c389tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x836e03f72aa4db80fdcaa6c9a0002478002800050e0001dcbe05805b80fdcaa6c900000e0bde680fbbc92a900000e0a1e680fbbc9041a03eef25b2680fbbc9979a03eef26eaa8000382
noncomputable def c389tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672119721) c389tll c389tlr
noncomputable def c389trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf79a03f659805b800756e879a03f659bdef772ff36041a03f659a5e680fd96687bddcbfcd810f772ff366cbddcbfcda4d9772ff360021dcbfcda0d9772ff36f365dcbfcda5ef772ff36
noncomputable def c389trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8364001dbdfcd900076f797bc7ee5afdb2f1fb96bf87bc7ee5affdef1fb96bf00207ee5afcb750000a9f6dd40002a7c0550000403936e001d5bbcdb800756e9364000100c10f1fb96bf
noncomputable def c389tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2257944868206) c389trl c389trr
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4182091226282) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1fa7ee40038000), (unpackWindows 23 3 5 0x1ef7a5ef43de6cbc087bcdbc9b7836e02dfcd949b283640043de6cbcd879ad934106b6ea2dd402a80028000), c389t⟩
theorem c389tll_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tll.values = true := by
  decide +kernel
theorem c389tlr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tlr.values = true := by
  decide +kernel
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672119721) c389tll c389tlr (by decide +kernel) c389tll_closed c389tlr_closed
theorem c389trl_closed : every (GhostNGram.checkLocal c389M c389S 2) c389trl.values = true := by
  decide +kernel
theorem c389trr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389trr.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2257944868206) c389trl c389trr (by decide +kernel) c389trl_closed c389trr_closed
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 2) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4182091226282) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 16847365597
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc40320fc73f13fc70fc03c70f000c00f003f30f1
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03fcf0cfc3ff0fccec00f0ce30380ce33383c3
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 20687429217
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf320cf3700320cfc400f100fc403cd0f3c0f0f0033c0c0f0000c000f00c3c0fcf0
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf3f03cfccf3f300fc03c3000ffc03f3f3380cce0f33830ce03c3800ce3c338c003
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0x3c3300), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 2) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 2) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 20687437217
noncomputable def c392tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff00f3c0fcf00cfc0f0f0000c0c0f00c3c00cf0
noncomputable def c392tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f20cf340fcdc00c80ff1003c403f10cfc403cd
noncomputable def c392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c392tll c392tlr
noncomputable def c392trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf030cf383fce3000c3cce0c03830ce3c338fcce
noncomputable def c392trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcccff30fffcf3ff00fc0f3f33cfcc0ff
noncomputable def c392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49215) c392trl c392trr
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c392t⟩
theorem c392tll_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tll.values = true := by
  decide +kernel
theorem c392tlr_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tlr.values = true := by
  decide +kernel
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c392tll c392tlr (by decide +kernel) c392tll_closed c392tlr_closed
theorem c392trl_closed : every (GhostNGram.checkLocal c392M c392S 2) c392trl.values = true := by
  decide +kernel
theorem c392trr_closed : every (GhostNGram.checkLocal c392M c392S 2) c392trr.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 2) c392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49215) c392trl c392trr (by decide +kernel) c392trl_closed c392trr_closed
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 2) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 20687509217
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff700320cfc40ff10cff40ff00ffc0f0f0000c0c0f00cfc000f1
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffccfff303fc03ff30ffc3fce3000c33ce0c038f0ce03f3bc03f
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 2) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 20687517217
noncomputable def c394tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00c8300e0cff433f103fc40ffd0ffc033f003fc0f0f0000c0c0f000fc000f1
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff33ffc03ff003fcc0ff30ffcc00303f0c0fce00f3833ce0ff3bc03f
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c394t⟩
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tl.values = true := by
  decide +kernel
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 2) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 2) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 21967365217
noncomputable def c395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f133c7cf10fc40f100c00f0c3c30f1
noncomputable def c395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffccec00fc0effc40323038cce
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c395t⟩
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tl.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tr.values = true := by
  decide +kernel
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 23247365237
noncomputable def c396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1cf30fccff300ccc3330f000c00f000303cc
noncomputable def c396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003c0fcc0e333bcce00c8cf2cfc4ff1ffc7cf2
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c396t⟩
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tl.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tr.values = true := by
  decide +kernel
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 23247365297
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc80ff203fc700323c3c80fcc003c40ff0000c0c0f00cf3033f1
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff33ffcc0ff00ffcc3ff0ff38c0030c038f0ce0cf3bc03f
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 2) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 2) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 23247365337
noncomputable def c398tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf103c3033cc0ff30ccf0000c00c30303c0cff0
noncomputable def c398tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc8fcf2c0fcb0f320ffc70032c30c8f0f2
noncomputable def c398tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c398tll c398tlr
noncomputable def c398trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3000cf3ce3ff38f0ce3ffc8300e0f038fcce
noncomputable def c398trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fffccfff0fffcf3f33c0fc03ff30ffc0ff
noncomputable def c398tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52227) c398trl c398trr
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200690) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 4 3 2 0x3c3300), c398t⟩
theorem c398tll_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tll.values = true := by
  decide +kernel
theorem c398tlr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tlr.values = true := by
  decide +kernel
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c398tll c398tlr (by decide +kernel) c398tll_closed c398tlr_closed
theorem c398trl_closed : every (GhostNGram.checkLocal c398M c398S 2) c398trl.values = true := by
  decide +kernel
theorem c398trr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398trr.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 2) c398tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52227) c398trl c398trr (by decide +kernel) c398trl_closed c398trr_closed
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 2) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200690) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 23247365377
noncomputable def c399tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff1c00c803f103f3000f10cfc40ff000f300cf0000c0c0f000fc033cc
noncomputable def c399tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0380f0e0cfc80ff20ffc83cf23f3c8f0f2003c830f2033c803f2
noncomputable def c399tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c399tll c399tlr
noncomputable def c399trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc3000fcc00303f383fce00f0cfcce00f380cce0c338f0ce0f33833ce
noncomputable def c399trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffccfff333fc03ff30ffc00ff303fccf3ff00fc0f3ff3cfc0cff
noncomputable def c399tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49215) c399trl c399trr
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c399t⟩
theorem c399tll_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tll.values = true := by
  decide +kernel
theorem c399tlr_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tlr.values = true := by
  decide +kernel
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c399tll c399tlr (by decide +kernel) c399tll_closed c399tlr_closed
theorem c399trl_closed : every (GhostNGram.checkLocal c399M c399S 2) c399trl.values = true := by
  decide +kernel
theorem c399trr_closed : every (GhostNGram.checkLocal c399M c399S 2) c399trr.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49215) c399trl c399trr (by decide +kernel) c399trl_closed c399trr_closed
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 2) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 23247365397
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f23f3c803f23c3c80ff1c00c80cf2003c433cc03f3003f0000c0c0f003fc033f1
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff333fcc3fff3cffc03f03cfcc0ff3000c33ce0ff38f0ce0ffc8300e3f3380f03
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 2) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 2) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 23247365477
noncomputable def c401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7ffc03c70f10ff33fc00c00f0c3c0ffc
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcccef33b00333cbcf23fc7ff100c8c0e
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c401t⟩
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 23247365497
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc8300e0cfcb00323c3c80ff20cfc40ffc003c40ff0000c0c0f00cff00ff1
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfff0fffc33ff00ffcc3ff03fffc03f303fc3fce0cf380fce3000cf0ff
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 2) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 2) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 23247365537
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c833f103fc700320cff00ffc000c0c0f003fc000f1
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fffc03f303fcc3ff0cf383fce0ffc8300e3c338c003
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 2) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 2) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 23247365577
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc80ff203fc700323c3c80ffc003c40ff0000c0c0f00cff033f1
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffccfff303fc03ff30ffc3fce3000c33ce0c038f0ce03f3bc03f
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 2) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 23247365597
noncomputable def c405tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc83ff200fcb00323c3c833f20cfc40ffc003c40ff0000c0c0f00cff00ff1
noncomputable def c405tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff00ffc00ff303fcc3ff03f0c3fce3000c33ce3c33803ce03f3bc03f
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c405t⟩
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tl.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 2) c405tr.values = true := by
  decide +kernel
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 2) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 24527365217
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f100c00f0c3c30f1
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc00ccc3f30fccec038c0e3338003
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 1487685337
noncomputable def c407tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f133c43cc0c300cc03c40f00fc033000c3030ccc000c
noncomputable def c407tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x38c0ecfc8ff2ffc80f2c3c80320fc73f10cc83f2
noncomputable def c407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c407tll c407tlr
noncomputable def c407trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00c3033f3bfce000ccce0f3bf0e0c38f0e033b3ce
noncomputable def c407trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfcc3c0cfc33c00fc03c3c3030f0c3cf0c30f
noncomputable def c407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c407trl c407trr
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c407t⟩
theorem c407tll_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tll.values = true := by
  decide +kernel
theorem c407tlr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tlr.values = true := by
  decide +kernel
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c407tll c407tlr (by decide +kernel) c407tll_closed c407tlr_closed
theorem c407trl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407trl.values = true := by
  decide +kernel
theorem c407trr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407trr.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c407trl c407trr (by decide +kernel) c407trl_closed c407trr_closed
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 1487685537
noncomputable def c408tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff003c03f03f000c00f0c3c33f0
noncomputable def c408tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c803203c8ff1c3c43f1cfc7ff1
noncomputable def c408tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c408tll c408tlr
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0cf0f3f00fff3b003033f3cef3383ce303b3f23fcbff23338fce
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c408t⟩
theorem c408tll_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tll.values = true := by
  decide +kernel
theorem c408tlr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tlr.values = true := by
  decide +kernel
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c408tll c408tlr (by decide +kernel) c408tll_closed c408tlr_closed
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 2767733217
noncomputable def c409tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xd0c37cf1c3c4cf10fc40310cc433000c3030ccc00f1
noncomputable def c409tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff2003b3f233c83f23fc8f3203c8c320f340320ccb0f2
noncomputable def c409tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c409tll c409tlr
noncomputable def c409trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c00cfce0f3b3ceff380cec338f0ef03830efc38cce
noncomputable def c409trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cf0c3f30fc33f3c3003f0c3cc0c0c30f0f00f
noncomputable def c409tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c409trl c409trr
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c409t⟩
theorem c409tll_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tll.values = true := by
  decide +kernel
theorem c409tlr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tlr.values = true := by
  decide +kernel
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c409tll c409tlr (by decide +kernel) c409tll_closed c409tlr_closed
theorem c409trl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409trl.values = true := by
  decide +kernel
theorem c409trr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409trr.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c409trl c409trr (by decide +kernel) c409trl_closed c409trr_closed
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 2767813217
noncomputable def c410tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f100c40f1c3c43f000c00f0c3c33f0
noncomputable def c410tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f200c8c3203c80fd3fc7ff100f43fd
noncomputable def c410tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c410tll c410tlr
noncomputable def c410trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cec338ccef338c0ecfc8ff2ffc80ce
noncomputable def c410trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3c00f3f3bfcec00f00f
noncomputable def c410tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c410trl c410trr
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c410t⟩
theorem c410tll_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tll.values = true := by
  decide +kernel
theorem c410tlr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tlr.values = true := by
  decide +kernel
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c410tll c410tlr (by decide +kernel) c410tll_closed c410tlr_closed
theorem c410trl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410trl.values = true := by
  decide +kernel
theorem c410trr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410trr.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c410trl c410trr (by decide +kernel) c410trl_closed c410trr_closed
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 7887685217
noncomputable def c411tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ee13aa9016bb84eaa6aae00109b80000000ca040006e132812d547dc26c2b551f709b0000000006000001f709b001547dc26c0aae00109b8
noncomputable def c411tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa03eeea8002800050e00007ddd8580550007da2ad54084f3c4aa40000382ad6bb84eaa40550213cf12d54084f3c72ae0000382
noncomputable def c411tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780323076777) c411tll c411tlr
noncomputable def c411trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b551f776662ab8001ddbab5a9f7054e01547ddd998b551f77666000a7dc153805a9f7054eaab203eeea8aac801054eaab20041538b5a9f7054e
noncomputable def c411trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaa9803ee17eb5500fbe43001803ee17caa600fb85f5654000390c05500fbe435654001f7c80550000403571c000207cb5500fbe43
noncomputable def c411tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2932925822830) c411trl c411trr
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733500914602) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xfb3ee000400038000), (unpackWindows 13 3 5 0x555c2ab95564aacd6b52d6a02d559556aa2d5402a80028000), c411t⟩
theorem c411tll_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tll.values = true := by
  decide +kernel
theorem c411tlr_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tlr.values = true := by
  decide +kernel
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780323076777) c411tll c411tlr (by decide +kernel) c411tll_closed c411tlr_closed
theorem c411trl_closed : every (GhostNGram.checkLocal c411M c411S 2) c411trl.values = true := by
  decide +kernel
theorem c411trr_closed : every (GhostNGram.checkLocal c411M c411S 2) c411trr.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2932925822830) c411trl c411trr (by decide +kernel) c411trl_closed c411trr_closed
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 2) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733500914602) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 14287685237
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc8cf1f3c40f1cf30fccc3c4ccc03330ccc030030c0c000c30303cc
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff0033f3bfce03fc3ce303bc0e3fcb0f20fcb3f2ffcb3ce
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 14287685337
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33cb00f2303cb0332c00cb0c32c3cc83fcc0f33033cc03c300030030c0030c0c33000f1
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff33c0c03ff3300c0fce3000cc3030c038cff20ffc833f2c0fc8c3f2c3fc83c0e
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 2) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 2) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 14287685377
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7cddc59da6000091e00017b9ce0800066f7382000a000143992400003820000739ce080000003281000000006000ea80078642a900000e080005ce7382
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xed0007643001c03e6b7c00766f9bea0154000100f4c9000040300017cdeee9da600f9bcad324001f28800280f9baa03b47cdf2c800700f0d56
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817045666) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x337c80f9be6e7cdf37bdee7b9ce739c0038000), (unpackWindows 7 3 5 0x76b4c9000e769802a80028000), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 2) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 2) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817045666) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 14287685477
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc8300ef03c833f2ccfcb00f1c00cb30fc000c030fc003c4c0f2
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303ff30ffcc003f000c03fff3f383fce03f3b0fce33f3b3fce
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 2) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 14287685597
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc803203cb0f23ff00f100c0c3c33f30f1
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff3ce3fc8c0e0f3b003
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 20687733217
noncomputable def c417tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20acb2acaa882a0cab2aa32a832acaa82ab2cab2aa0002b2acaa80000000060000032ac1800001dab0600aa832acaa8
noncomputable def c417tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaa81f7daa882b3dab2aa32acf6acaa8000a7df6aa32a876acaa8000bdab2aa0aa876acaa882a1dab2aa0aacf6acaa8
noncomputable def c417tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3482332089000) c417tlll c417tllr
noncomputable def c417tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55956150000000ca0400055832810001b9d4a072ac9f7daa8caa07df6aa0aac9f7daa882b27df6aa00001f73ab8
noncomputable def c417tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x159555956655655bed73040555595665541556559940556fb5cc1015556573055055595cc1565556573055056fb5cc1
noncomputable def c417tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 117134869) c417tlrl c417tlrr
noncomputable def c417tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244153432744) c417tll c417tlr
noncomputable def c417trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x280fbbaa000bdab14380001f777160154001f688002800050e5415bed59955956fb56652a900000e08002b2ac50e
noncomputable def c417trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaacf6ac5562aa1dab155a0a876ac556caa1dab155a0acb2ac55682a0cab155b2a832ac5562ab2cab155b2acb2ac556
noncomputable def c417trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732345058646) c417trll c417trlr
noncomputable def c417trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5500004032ab27df555a0ac9f7d556cab27df555a0a81f7d556cab3dab15580029f735562aa07df555b2a81f7d556
noncomputable def c417trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x159500fbef7015403efb3c00700fb9df541403efbdd5056fb5833541556560cd59555958330155bed60cd5956fb5833
noncomputable def c417trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22906755123) c417trrl c417trrr
noncomputable def c417tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245452809558) c417trl c417trr
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22934148709) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1f7d01f7bed6aca9f73ed58cab00038000), (unpackWindows 11 3 5 0x195660ac9559caa10540aa82b2a541402a80028000), c417t⟩
theorem c417tlll_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tlll.values = true := by
  decide +kernel
theorem c417tllr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tllr.values = true := by
  decide +kernel
theorem c417tll_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3482332089000) c417tlll c417tllr (by decide +kernel) c417tlll_closed c417tllr_closed
theorem c417tlrl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tlrl.values = true := by
  decide +kernel
theorem c417tlrr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tlrr.values = true := by
  decide +kernel
theorem c417tlr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 117134869) c417tlrl c417tlrr (by decide +kernel) c417tlrl_closed c417tlrr_closed
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244153432744) c417tll c417tlr (by decide +kernel) c417tll_closed c417tlr_closed
theorem c417trll_closed : every (GhostNGram.checkLocal c417M c417S 2) c417trll.values = true := by
  decide +kernel
theorem c417trlr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417trlr.values = true := by
  decide +kernel
theorem c417trl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732345058646) c417trll c417trlr (by decide +kernel) c417trll_closed c417trlr_closed
theorem c417trrl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417trrl.values = true := by
  decide +kernel
theorem c417trrr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417trrr.values = true := by
  decide +kernel
theorem c417trr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22906755123) c417trrl c417trrr (by decide +kernel) c417trrl_closed c417trrr_closed
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245452809558) c417trl c417trr (by decide +kernel) c417trl_closed c417trr_closed
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 2) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22934148709) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 20687757217
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f20cfc80fcdc00c8c0f20ffc000f1000c033f003fc00ff1
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff33ffcc0ff00ffcc3ff0ff38c0030c03833ce03f380f03
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 2) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 20687813217
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc80ffdc00c8c0f20ffc000f1000c033f003fc00ff1
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff00ffcc3ff03ffcc0030cf380fce0ff38c0ff
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 2) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 2) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 20687837217
noncomputable def c420tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc8300e03ff70032303c83ff0003c433f0000c003f003fc00ff1
noncomputable def c420tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff33ffcc0ff00ffcc3ff3000c0fc30cf380fce0ff3800ff
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c420t⟩
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tl.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tr.values = true := by
  decide +kernel
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 2) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 399693277
noncomputable def c421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c0f20fc8c0e03c40cd00c0c300030032
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c421t⟩
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  decide +kernel
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 399853277
noncomputable def c422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc80f103340323cc000c00c0c300cc030c
noncomputable def c422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3030f0c30f0f0030fc8c0e3c3b303
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c422t⟩
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tl.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tr.values = true := by
  decide +kernel
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 399373357
noncomputable def c423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303b00333c80cd30c8ff20cc43cc00c400c00c0c3003300f1
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c423t⟩
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  decide +kernel
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 398253377
noncomputable def c424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30030008c0e000c0f100c0c3000300cd
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c424t⟩
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  decide +kernel
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 399693377
noncomputable def c425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c0f20fc8c0e03c40cd00c0c300030032
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c425t⟩
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  decide +kernel
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 399853377
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3cc0c0c33c38032303b00303c400c0c3033000c0c303cc00cd
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 396813397
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cc0e000c0f100c0c3000300cd
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 397773577
noncomputable def c428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0f0c33c380c2303b00303c403c0cf033000c0c303cc00cd
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c428t⟩
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  decide +kernel
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 398093577
noncomputable def c429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3c00f30330383020308f0e033433c03c4f3000c0c3000f0002
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c429t⟩
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  decide +kernel
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 398253577
noncomputable def c430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0f0c3c00cc0e3c38303033433c03c4f3000c0c3000f00c2
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c430t⟩
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  decide +kernel
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 399693577
noncomputable def c431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300303c83f230380f100c0c3000f00cd
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c431t⟩
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  decide +kernel
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 399853577
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0f0c30f0f0033038f0ecc0c0cd0cf00f13cc003030c033000f00f2
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 396813597
noncomputable def c433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f0c3c00cc0e3c3b30303c403c0cf033000c0c303cc00cd
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c433t⟩
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  decide +kernel
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 397781397
noncomputable def c434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c00c0cd3008c0e00c40f100c0c30003000d
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c434t⟩
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  decide +kernel
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 397781577
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x340310cc40f13cc003c00c0c300cc033c
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30cf0ec00f3030308cc20334c023c08c0e
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 1) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 397781597
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x340310cc40f13cc003c00c0c300cc033c
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30f003cc0c0c33308c0e0334c023c08f0e
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 4238261217
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00c00f3008c0e000c00d033403100c0c3003c4002
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 8078261217
noncomputable def c438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc02303b00303c400d00c0c3000c40cd
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c438t⟩
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  decide +kernel
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 10638261217
noncomputable def c439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00c00f3008c0e000c00d033403100c0c3003c4002
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c439t⟩
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  decide +kernel
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 11918261217
noncomputable def c440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003003cc02303800303c400d00c0c3000c40cd
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c440t⟩
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  decide +kernel
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 20878261217
noncomputable def c441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff00300fcc0e0f34c02333800d03c43f133c003030c00f000c40cd
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c441t⟩
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  decide +kernel
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 23438261217
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300800d0c340cd00c433100c0c303cc00f1
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff303c30c03f3c3b0030308cc23038303
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 24718261217
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f1003430d3cc003100c0c300cc0331
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc0c3c30c03f3c3b0033c08cc2303b303
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 399381337
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c40031003c43330000c0303000cc000cc
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3030c330e3000c303200c3400cd03334300e
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 2) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 399381357
noncomputable def c445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303b00333c80cd30c8ff203c40310cc40cc00c0c300f3000d
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c445t⟩
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  decide +kernel
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c446M : Machine 4 := unpackMachine4 399381397
noncomputable def c446tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x334000d030340f31030c40331003c40fcc0333003cc0f0c000300c0c00c30003300031
noncomputable def c446tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf0330c0c0f033300c3c0e3000c03030ffc83cf20cfc83f320f0c833320c3c8300e
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c446t⟩
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tl.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tr.values = true := by
  decide +kernel
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 2) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 11919701217
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00c00f30380ce000c00d033403100c0c3003c4c32
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 24719701217
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30d003c40cf1000343330000c0303000cc00031
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3000c00c33030c330e0333430320c03800ce
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 2) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 8079861217
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc8cf2033400d0c34c3203c40310cc433000c0c303cc03f1
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf033f00fcc3f0cfc30f003cc0ccce3038f0e3f3b3c3
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 10639861217
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf20cc8f32033400d0c34c3203c40310cc433000c0c303cc03f1
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc33c3cfcc3f3c3c03c0cf030f003cc0ccce3038f0e3f3b0c3
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 11919861217
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcc83c320ccc800cd000340c0d0c0c80f31030c403310f0c000300c0c00c30000c400f1
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcf0333c03cf33c0cc30303c0c00cf3300c3c0e3000c3ff20f3c833f20c0380303
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 2) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 20879861217
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f10fc400d0fc0ff000c0c3033c0031
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0fc0ffc3fcfce30c8c0e333b003
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 23439861217
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f23cc8cf2033400d0c34c3203c40310cc433000c0c303cc03f1
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ffccff3c3c0fc0ffc30f003cc0ccce3038f0e3f383c3
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 4238277217
noncomputable def c454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3038003c00c0cd00c0c3003c4002
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c454t⟩
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  decide +kernel
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 4239877217
noncomputable def c455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80320cc80f23cc00f100c0c300cc00cd
noncomputable def c455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f0f0f3c3003c0c33c3b003cc0f0c3
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c455t⟩
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tl.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tr.values = true := by
  decide +kernel
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 10637797217
noncomputable def c456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0ec00c0cd00c0c3003c4002
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c456t⟩
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  decide +kernel
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 10638277217
noncomputable def c457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3038003c00c0cd00c0c3003c4002
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c457t⟩
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  decide +kernel
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 10639877217
noncomputable def c458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fc30c00fcc0cf0ec00c0c300c80f1033433000c0c303cc0c0e
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c458t⟩
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  decide +kernel
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 11916837217
noncomputable def c459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c003c00c0cd00c0c3003c4c0e
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c459t⟩
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  decide +kernel
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 23437797217
noncomputable def c460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33fcc0cf0ec00f0c303080f1033433000c0c303cc0c0e
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c460t⟩
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  decide +kernel
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 23438277217
noncomputable def c461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33fcc0f0030c0f0c330380cd0308f3000c0c3003c4f0e
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c461t⟩
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  decide +kernel
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 23439877217
noncomputable def c462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff3c300ff0c3c00f3030f0cc0e03340f23cc003030c033003c4f0e
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c462t⟩
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  decide +kernel
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 24716837217
noncomputable def c463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f030f003cc0f0c330380f1033433000c0c303cc0f0e
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c463t⟩
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  decide +kernel
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 396853217
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303c30cc0e3c3b0033cc00f100c0c300cc00cd
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 397021237
noncomputable def c465tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf331fccc403310ccc73331cc0c0c00c000c300300c0c3c00c
noncomputable def c465tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300e3000cf0c2fc308300e30337c0cd303c7c0f10033430c2
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c465t⟩
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tl.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tr.values = true := by
  decide +kernel
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 2) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 397021277
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf331fccc4333130cc7c331cccc7c00c00cc73030000c03030300330331
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc038c003cc308f0c2fc30bc0cdc000b00cdc03c400cd3033430c2
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 2) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 397021337
noncomputable def c467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30030334cc2303833100c0c30c0300f1
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c467t⟩
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  decide +kernel
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 397021397
noncomputable def c468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00cc033308c0e000c33103c400c00c0c30c0300cd
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c468t⟩
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  decide +kernel
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 397021437
noncomputable def c469tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33100cc433313ccc4c03c000c03030cc0c3c03c
noncomputable def c469tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3000ff0c20c03830c200334c0cdf0334f0c2
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c469t⟩
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tl.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tr.values = true := by
  decide +kernel
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 2) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 397021497
noncomputable def c470t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00c30c20c038c00300cc400f1000c03030300f000cd
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c470t⟩
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 2) c470t.values = true := by
  decide +kernel
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 397021537
noncomputable def c471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30033f08c0e0f340f10334cc2cff303cc3f0cf000c0c303fc0331
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c471t⟩
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  decide +kernel
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 397021577
noncomputable def c472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30030334cc2303833100c0c30c0f00f1
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c472t⟩
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  decide +kernel
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 397021597
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10cf333c0cc4f3000c0c300cc303c
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330c0c3c30f0033308c0e3c3b303
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 397181217
noncomputable def c474tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3100c703130c4f3000c0c30f0c3f30
noncomputable def c474tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d003700d30340f1ccc4f31fcc70f1
noncomputable def c474tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c474tll c474tlr
noncomputable def c474trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c023337ccd30080cdcc34f0dfc370cd
noncomputable def c474trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30f003cc0cc0efc08cc2f308f0e
noncomputable def c474tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c474trl c474trr
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c474t⟩
theorem c474tll_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tll.values = true := by
  decide +kernel
theorem c474tlr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tlr.values = true := by
  decide +kernel
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c474tll c474tlr (by decide +kernel) c474tll_closed c474tlr_closed
theorem c474trl_closed : every (GhostNGram.checkLocal c474M c474S 1) c474trl.values = true := by
  decide +kernel
theorem c474trr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474trr.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c474trl c474trr (by decide +kernel) c474trl_closed c474trr_closed
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 397341217
noncomputable def c475tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc733130c4031c0c7c313cc0330ccc0c3000c3030f0c3f30
noncomputable def c475tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc340cdcc37c0d0c34f0dc037cf100370f1fcc40f133c4c0d
noncomputable def c475tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c475tll c475tlr
noncomputable def c475trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330bcc20308f02fc0b0c20c08c02f0080023337ccdc00b302
noncomputable def c475trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3c30c303000f003cc0f30e3c3bc0ec038c0e0c3bf0e
noncomputable def c475tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c475trl c475trr
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c475t⟩
theorem c475tll_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tll.values = true := by
  decide +kernel
theorem c475tlr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tlr.values = true := by
  decide +kernel
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c475tll c475tlr (by decide +kernel) c475tll_closed c475tlr_closed
theorem c475trl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475trl.values = true := by
  decide +kernel
theorem c475trr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475trr.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c475trl c475trr (by decide +kernel) c475trl_closed c475trr_closed
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 1677501217
noncomputable def c476tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc31f0c40f000c70310cc0f3000c0c30f0c3f30
noncomputable def c476tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30373f1003700d03c70f1ccc4f31fcc43f1
noncomputable def c476tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c476tll c476tlr
noncomputable def c476trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c023c08ccdf334c02fc340cd0c3730d3c370cd
noncomputable def c476trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3f303c30f00f3c38cce330bcc2303b003
noncomputable def c476tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c476trl c476trr
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c476t⟩
theorem c476tll_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tll.values = true := by
  decide +kernel
theorem c476tlr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tlr.values = true := by
  decide +kernel
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c476tll c476tlr (by decide +kernel) c476tll_closed c476tlr_closed
theorem c476trl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476trl.values = true := by
  decide +kernel
theorem c476trr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476trr.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c476trl c476trr (by decide +kernel) c476trl_closed c476trr_closed
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 14477501217
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd3ccc7f331003c40331000c03030cc0c03331
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00fcc003300fff0c2f033430c23c308300e
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 2) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 397821257
noncomputable def c478t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30030334cc2303833100c0c300c300f1
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c478t⟩
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  decide +kernel
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 397821277
noncomputable def c479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3c00f30330380c23308f0e03c430c0cc433000c0c303cc00cd
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c479t⟩
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  decide +kernel
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 397821297
noncomputable def c480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3cc0c0c33c38cc2303b00303c430c0cc433000c0c303cc00cd
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c480t⟩
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  decide +kernel
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 397821337
noncomputable def c481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303c30cf0e3308c0ec00c33103c4f3000c0c300c300cd
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c481t⟩
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  decide +kernel
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 397821377
noncomputable def c482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0f0c33c38cc2303b003033433103c4f3000c0c300c30002
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c482t⟩
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  decide +kernel
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 397821397
noncomputable def c483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0f0c3000cc0e3c3b003033433103c4f3000c0c300c30cc2
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c483t⟩
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  decide +kernel
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 397821457
noncomputable def c484tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0c3cf0f033c3cc3f3000c0c30f0c003c
noncomputable def c484tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x340f133c7cf10cc4f3100c4c31f0c7f31
noncomputable def c484tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c484tll c484tlr
noncomputable def c484trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0bccd300bc02fc340cdf03430d3c34ccd
noncomputable def c484trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c3fc3b003cc0fc0e330bcc23038f0e
noncomputable def c484tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c484trl c484trr
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c484t⟩
theorem c484tll_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tll.values = true := by
  decide +kernel
theorem c484tlr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tlr.values = true := by
  decide +kernel
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c484tll c484tlr (by decide +kernel) c484tll_closed c484tlr_closed
theorem c484trl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484trl.values = true := by
  decide +kernel
theorem c484trr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484trr.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c484trl c484trr (by decide +kernel) c484trl_closed c484trr_closed
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 397821557
noncomputable def c485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3303c30cf0e3308c0ec00c33103c4f3000c0c300cf00cd
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c485t⟩
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  decide +kernel
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 397821577
noncomputable def c486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3c00f30330380c23308f0e03c433c0cc433000c0c303cc00cd
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c486t⟩
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  decide +kernel
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 397821597
noncomputable def c487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3cc0c0c33c38cc2303b00303c433c0cc433000c0c303cc00cd
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c487t⟩
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  decide +kernel
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 398141217
noncomputable def c488t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c3cc0c0c33c38c0e0c3b003033433103c433000c0c303cc0cc2
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c488t⟩
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  decide +kernel
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 1678301217
noncomputable def c489tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33130c7c3100c40f0c3c30313cc0330ccc0c3000c3030f0c3f30
noncomputable def c489tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3037c0d0034ff1ffc700d0fc4cf1f3c40f13cc7f31c3c73f1
noncomputable def c489tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c489tll c489tlr
noncomputable def c489trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ef308c0efc0bc023c08cc2f3370cd3337f0dcc34f0d0334c02
noncomputable def c489trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c3cc0ff03f30f003f303c30fccefc38ccec00f00f
noncomputable def c489tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c489trl c489trr
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c489t⟩
theorem c489tll_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tll.values = true := by
  decide +kernel
theorem c489tlr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tlr.values = true := by
  decide +kernel
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c489tll c489tlr (by decide +kernel) c489tll_closed c489tlr_closed
theorem c489trl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489trl.values = true := by
  decide +kernel
theorem c489trr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489trr.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c489trl c489trr (by decide +kernel) c489trl_closed c489trr_closed
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 4238301217
noncomputable def c490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fcc0f0c3c00cc0e3c3830303080f10334f3000c0c300cc4cc2
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c490t⟩
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  decide +kernel
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 8078301217
noncomputable def c491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c30c3f0033038f0ecc0c0f10334f3000c0c300cc4cc2
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c491t⟩
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  decide +kernel
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 10638301217
noncomputable def c492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fcc0f0c3000cc0e3c3b00300080f10334f3000c0c300cc4cc2
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c492t⟩
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  decide +kernel
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 11918301217
noncomputable def c493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30c30fc00cf0e000f30333080f10334f3000c0c300cc4c0e
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c493t⟩
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  decide +kernel
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 20878301217
noncomputable def c494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc23f080cd03c43f10f34cf03fc0f3000c0c3003c0331
noncomputable def c494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffc0fc33fccff303c30cfce3c38ccec00f3c3
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c494t⟩
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tl.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tr.values = true := by
  decide +kernel
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 23438301217
noncomputable def c495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fcc0f0c3c00cc0e3c3830303080f10334f3000c0c300cc4cc2
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c495t⟩
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  decide +kernel
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 24718301217
noncomputable def c496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f030f0c3c00cc0e3c3b303033433103c433000c0c303cc0cc2
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c496t⟩
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  decide +kernel
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 398621237
noncomputable def c497tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3a3471500006bb8a040005dd47150000ea38a04059800645c0000000ca04000468e2810166e8c63400599aee8d0016777463400028006ba800000000600b340000c982cda001aea0059c6318d0
noncomputable def c497tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x26d500003032cda00015980550000303000b18d26e8002ddd49ba000ae8d26e800280d79ba000b18c6934002ddd1a4d000ae8c693405980d77350000035dc5405980196a1000a6bba934002800050e
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73615125) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x6bc63474697752318ba31bba26bb80030000), (unpackWindows 4 3 5 0x16659b40028000), c497t⟩
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tl.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tr.values = true := by
  decide +kernel
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 2) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73615125) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 398621257
noncomputable def c498tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5ac2739d8016a01ce76005ada139d8016a39ce762afa80039d8000000006015b38000180000a00232c005aced09d8
noncomputable def c498tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1198150001685a0540004276815000139da0540004ed0281016a0021590000000328100010b40a040002330281
noncomputable def c498tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24375671256) c498tll c498tlr
noncomputable def c498trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ce73b55000b684ed540028e73b55000b09ced54002ced0b552d54000368405a8ed07a9016a39da0f4b578073b55
noncomputable def c498trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x560000403000b09dab08002ce76ac2000a0466b08002da16ac2aab60000e08002800060e2d5e01dab080028e76ac2
noncomputable def c498tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778731743341) c498trl c498trr
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2932791589661) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x46673b42761ced685803b4e7384e639ced0980739da000200018000), (unpackWindows 6 3 5 0x2aad80b52d5e5aa80028000), c498t⟩
theorem c498tll_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tll.values = true := by
  decide +kernel
theorem c498tlr_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tlr.values = true := by
  decide +kernel
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24375671256) c498tll c498tlr (by decide +kernel) c498tll_closed c498tlr_closed
theorem c498trl_closed : every (GhostNGram.checkLocal c498M c498S 2) c498trl.values = true := by
  decide +kernel
theorem c498trr_closed : every (GhostNGram.checkLocal c498M c498S 2) c498trr.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778731743341) c498trl c498trr (by decide +kernel) c498trl_closed c498trr_closed
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 2) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2932791589661) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 398621277
noncomputable def c499t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3000ff0f20c03bc03200337c0cd0c3cbf33100cc4f3313c03000300c0c33030fc03000f1
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c499t⟩
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 2) c499t.values = true := by
  decide +kernel
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 398621297
noncomputable def c500tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf100c34f00c030c403313c3c0f3f0000c030303c0c0fff0
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf000c30f20c038c0030ff3433320033430cd0cf343f32
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c500t⟩
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tl.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 2) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 398621337
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec00c0f10334cf23033c0c00c0c300030331
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 398621377
noncomputable def c502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30030334cf2303833100c0c30f0300f1
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c502t⟩
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  decide +kernel
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 398621457
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4e768150001075a0540003a7681500013b40a0400000032810000eb40a040002330281016b39ce76005ac1d39d8016ae9ce7600028008cb0000000006017b38000180016b683a76005a80085e4
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x560000403000b39dab080028119ac2000b075ab0aabd8000382000a0001838002ba76ac2000b39ced54002c1d3b55000ae9ced5405a8ed072daaf6000ec74b558000da1000b683ad54b55807686d
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1153045) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x1199cece9da0eb00769ce6e9ce0e98ed0b41c00200018000), (unpackWindows 5 3 5 0x557b016a5aac0028000), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 2) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1153045) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 398621477
noncomputable def c504tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x14651c54000323471500011a38a0400000032810000ca38a040001aee281016718c6340059d1918d00166c8c63400028006ba80000000060269c800018001663a3234005980064dc
noncomputable def c504tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa035e6e80550000303000ac8d26e8b348000c9a000b46526e8002c6349ba2cd2000e994002b231a4d000b18c69340028e8ca4d0000035dc540598074625000b4646934002800050e
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73615125) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x1af18d191a519400e918c5918d1911d1800180018000), (unpackWindows 4 3 5 0x16659a40028000), c504t⟩
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tl.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tr.values = true := by
  decide +kernel
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 2) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73615125) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 398621497
noncomputable def c505t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc00c30f20c038c00300cc400f1000c030303c0f000cd
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c505t⟩
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 2) c505t.values = true := by
  decide +kernel
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 398781217
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c37c0d0c3400d03c7cf1303433100c7c313cc003030c3c30fcc3f31
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30f003cc0cf0e303bc0efc38cf23ccbf3230c80cd3337ccdf0cbcf2
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 398941217
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcd3c37f0df03400d303430d0cc7f3000c7c3000c0c303cc00f1
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc0f0c3fc3bc0e3c3b003f3cbf3233cbc32f334c323cc8c0e
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 10639101217
noncomputable def c508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33c8c0ec00c0f100c0c300cc40cd
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c508t⟩
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  decide +kernel
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 11919101217
noncomputable def c509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f000f003003c0cd33c833100c0c3003c4c0e
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c509t⟩
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  decide +kernel
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 23439101217
noncomputable def c510t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303ff0fcc0e333b00303c40cd00c0c300cc4cf2
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c510t⟩
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  decide +kernel
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 24719101217
noncomputable def c511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0e3c380cd33c8ff23cc033100c0c300cc00f1
noncomputable def c511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ffcf0fc3fcc0f0c30f0ff3f
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c511t⟩
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tl.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tr.values = true := by
  decide +kernel
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 399421237
noncomputable def c512t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec00c0f10334cf203303cc00c0c300030331
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c512t⟩
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  decide +kernel
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 399421337
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0f303c30cf0e3fc8c0ec00c0cd0cc40f13cc003030c03300f30cf2
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 399421397
noncomputable def c514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf0f303c30f0033038f0e0c0ccf203c40cd0f3003030c0f300cc4ff2
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c514t⟩
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  decide +kernel
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 399421597
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33433103c4f3000c0c300cc03fc
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f0c30f0f0033fc8c0e3c3b303
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 11919741217
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfcc0f0c3c00cf0e0f3830333c80f10334f3000c0c300cc4c0e
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 24719741217
noncomputable def c517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff203c40cd33c8f3000c0c300cc0331
noncomputable def c517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0f0f3c303ff3033c383cec00f0c3
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c517t⟩
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tl.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tr.values = true := by
  decide +kernel
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 4239901217
noncomputable def c518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0e3fc800e33c833203c83f2033433103c433000c0c303cc0032
noncomputable def c518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf0c3c0cfcf0f0c30f0c00fcc0f0030c0c3ce3c380ce000c0c3
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c518t⟩
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tl.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tr.values = true := by
  decide +kernel
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 8079901217
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f0c3cf0f0033038f0ecc0ccf203c40cd3cc003030c03300cc4ff2
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 10639901217
noncomputable def c520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203c40cd0cc8f3000c0c300cc0331
noncomputable def c520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f0c3cf0f3033038f0ec00c0c3
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c520t⟩
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tl.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tr.values = true := by
  decide +kernel
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 11919901217
noncomputable def c521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f0c3cf0c3033c3b003cc0cff20334cf20cc403030c0f3003c4c0e
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c521t⟩
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  decide +kernel
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 20879901217
noncomputable def c522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf340f10fc40cd0fc0ff000c0c3033c0331
noncomputable def c522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff0ff0ffcfce3fc8c0e333b003
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c522t⟩
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tl.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tr.values = true := by
  decide +kernel
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 23439901217
noncomputable def c523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f203c40cd33c8f3000c0c300cc0331
noncomputable def c523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c3cf0f3033038f0ec00f0c3
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c523t⟩
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tl.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tr.values = true := by
  decide +kernel
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 24719901217
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c80f10334f3000c0c300cc0331
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c3cf0f3033038f0ec00f0c3
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 1677029217
noncomputable def c525tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f03cc3f3003c033000c0c30f0c3330
noncomputable def c525tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd3fc7ff103343f1c3c4cf1f3c73f1
noncomputable def c525tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c525tll c525tlr
noncomputable def c525trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330e303bc0e0c38f02f334302cc0bf02
noncomputable def c525trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f030f0c3c03f003fc38ccef33b303
noncomputable def c525tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c525trl c525trr
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c525t⟩
theorem c525tll_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tll.values = true := by
  decide +kernel
theorem c525tlr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tlr.values = true := by
  decide +kernel
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c525tll c525tlr (by decide +kernel) c525tll_closed c525tlr_closed
theorem c525trl_closed : every (GhostNGram.checkLocal c525M c525S 1) c525trl.values = true := by
  decide +kernel
theorem c525trr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525trr.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c525trl c525trr (by decide +kernel) c525trl_closed c525trr_closed
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 2957029217
noncomputable def c526tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc33330c0cc0c330f0cc0f030fc0c03030000c0c030cc0c00330
noncomputable def c526tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c700f1333c3ccf0c00c7c0f0033c300f0fccc000f0303c30cf0
noncomputable def c526tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62256) c526tlll c526tllr
noncomputable def c526tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc4c3f13f3c7fcf100fc7ccf10f3c70cf1cc3c40cf1333c73cf1
noncomputable def c526tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cd3c334c0cdf033430cdfcfc400cd0cfc733f13cfc700cd
noncomputable def c526tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c526tlrl c526tlrr
noncomputable def c526tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c526tll c526tlr
noncomputable def c526trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c08c302ff334300200c083ccdcf334cccd033370ccdf3334fccd
noncomputable def c526trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c30e0cc38030ec0c38c30efcc08300e0cc0b33023cc08f00e
noncomputable def c526trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246530) c526trll c526trlr
noncomputable def c526trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3000fc003cf338fcceff338f0cefc33830ce3cc3bf30ecc3383cce
noncomputable def c526trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30ff0c3fccc33003fc00f0330f0cc3c030cc0c3f030cccc3
noncomputable def c526trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 195) c526trrl c526trrr
noncomputable def c526tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c526trl c526trr
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c526t⟩
theorem c526tlll_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tlll.values = true := by
  decide +kernel
theorem c526tllr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tllr.values = true := by
  decide +kernel
theorem c526tll_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62256) c526tlll c526tllr (by decide +kernel) c526tlll_closed c526tllr_closed
theorem c526tlrl_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tlrl.values = true := by
  decide +kernel
theorem c526tlrr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tlrr.values = true := by
  decide +kernel
theorem c526tlr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c526tlrl c526tlrr (by decide +kernel) c526tlrl_closed c526tlrr_closed
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c526tll c526tlr (by decide +kernel) c526tll_closed c526tlr_closed
theorem c526trll_closed : every (GhostNGram.checkLocal c526M c526S 2) c526trll.values = true := by
  decide +kernel
theorem c526trlr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526trlr.values = true := by
  decide +kernel
theorem c526trl_closed : every (GhostNGram.checkLocal c526M c526S 2) c526trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246530) c526trll c526trlr (by decide +kernel) c526trll_closed c526trlr_closed
theorem c526trrl_closed : every (GhostNGram.checkLocal c526M c526S 2) c526trrl.values = true := by
  decide +kernel
theorem c526trrr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526trrr.values = true := by
  decide +kernel
theorem c526trr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 195) c526trrl c526trrr (by decide +kernel) c526trrl_closed c526trrr_closed
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c526trl c526trr (by decide +kernel) c526trl_closed c526trr_closed
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 2) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 4237029217
noncomputable def c527tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f1303c3c0f0003c400f0000c03030cc0c300f0
noncomputable def c527tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cd3cfc7f3f10033433f1c0fc4c3f1f0fc733f1
noncomputable def c527tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c527tll c527tlr
noncomputable def c527trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf302f0c083302ccc0b0302f0337000200c08c302
noncomputable def c527trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf003cc0033003cf0ce0c03830cecc33bf0ce
noncomputable def c527tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258818) c527trl c527trr
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c527t⟩
theorem c527tll_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tll.values = true := by
  decide +kernel
theorem c527tlr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tlr.values = true := by
  decide +kernel
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c527tll c527tlr (by decide +kernel) c527tll_closed c527tlr_closed
theorem c527trl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trl.values = true := by
  decide +kernel
theorem c527trr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trr.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258818) c527trl c527trr (by decide +kernel) c527trl_closed c527trr_closed
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 2) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 9357029217
noncomputable def c528tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0ccc0f30fcc3c3000c303030c0330
noncomputable def c528tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc43f13fc4cf130c7c3103c7cf1
noncomputable def c528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12528) c528tll c528tlr
noncomputable def c528trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e303bc0e0c383023337ccdf00bf02
noncomputable def c528trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3f0c3c03f303333bccec00c0c3
noncomputable def c528tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c528trl c528trr
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c528t⟩
theorem c528tll_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tll.values = true := by
  decide +kernel
theorem c528tlr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tlr.values = true := by
  decide +kernel
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12528) c528tll c528tlr (by decide +kernel) c528tll_closed c528tlr_closed
theorem c528trl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528trl.values = true := by
  decide +kernel
theorem c528trr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528trr.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c528trl c528trr (by decide +kernel) c528trl_closed c528trr_closed
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 14477029217
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc400cd00fc433f13cfc4c0f0f03c33030000c03030003c000f1
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300ffc03f3c33bf0ce3000ff3020c0383302f033403023cc0830ce
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 2) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 2) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 15757029217
noncomputable def c530tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc0033030cc3c330cc0c0f030000c3c0300c0c3f030
noncomputable def c530tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4ccf0f33c33031303c3c0f03ccc3f330003c00cf0
noncomputable def c530tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209712) c530tlll c530tllr
noncomputable def c530tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccfc7fcf100fc433f10f3c73cf13c3c7f0f1033c4fcf1
noncomputable def c530tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccdcc334f0cdfc337c0cdfcfc400cd3033430cd
noncomputable def c530tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c530tlrl c530tlrr
noncomputable def c530tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c530tll c530tlr
noncomputable def c530trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc0803020cc0b33023f337fccdf33343ccdcf334f002
noncomputable def c530trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30ef0c38330eccc38030e0c038f00efc038c30e
noncomputable def c530trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258818) c530trll c530trlr
noncomputable def c530trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc030cc003f000c00c30f338fcce0c338f0cefc33bfcce
noncomputable def c530trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33f300ffc03f30cfcccc3f030c0cc3c330fccc3
noncomputable def c530trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49347) c530trrl c530trrr
noncomputable def c530tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258830) c530trl c530trr
noncomputable def c530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c530tl c530tr
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c530t⟩
theorem c530tlll_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tlll.values = true := by
  decide +kernel
theorem c530tllr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tllr.values = true := by
  decide +kernel
theorem c530tll_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209712) c530tlll c530tllr (by decide +kernel) c530tlll_closed c530tllr_closed
theorem c530tlrl_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tlrl.values = true := by
  decide +kernel
theorem c530tlrr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tlrr.values = true := by
  decide +kernel
theorem c530tlr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c530tlrl c530tlrr (by decide +kernel) c530tlrl_closed c530tlrr_closed
theorem c530tl_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c530tll c530tlr (by decide +kernel) c530tll_closed c530tlr_closed
theorem c530trll_closed : every (GhostNGram.checkLocal c530M c530S 2) c530trll.values = true := by
  decide +kernel
theorem c530trlr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530trlr.values = true := by
  decide +kernel
theorem c530trl_closed : every (GhostNGram.checkLocal c530M c530S 2) c530trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258818) c530trll c530trlr (by decide +kernel) c530trll_closed c530trlr_closed
theorem c530trrl_closed : every (GhostNGram.checkLocal c530M c530S 2) c530trrl.values = true := by
  decide +kernel
theorem c530trrr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530trrr.values = true := by
  decide +kernel
theorem c530trr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49347) c530trrl c530trrr (by decide +kernel) c530trrl_closed c530trrr_closed
theorem c530tr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258830) c530trl c530trr (by decide +kernel) c530trl_closed c530trr_closed
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 2) c530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c530tl c530tr (by decide +kernel) c530tl_closed c530tr_closed
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 397189217
noncomputable def c531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30030c08c0e03c403030c00cd
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c531t⟩
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  decide +kernel
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 397349217
noncomputable def c532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c00e3038003033430200c0c3003c40c2
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c532t⟩
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  decide +kernel
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 397509217
noncomputable def c533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3c30f0033038f0ecc0c0f1033433000c0c303cc0302
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c533t⟩
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  decide +kernel
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 397829217
noncomputable def c534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303c30cc0e3c3b00303c40cd00c0c303cc0302
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c534t⟩
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  decide +kernel
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 397989217
noncomputable def c535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30f003cc0cc0e0c08f023c3800200340cd00c403030c0f3003c4c02
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c535t⟩
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  decide +kernel
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 398149217
noncomputable def c536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f0c33038f0ec00c0cd0008f3000c0c3003c4302
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c536t⟩
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  decide +kernel
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 398309217
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0f0c33c38003c00c0cd0c08f3000c0c3003c4c0e
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 398629217
noncomputable def c538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00c3cd0cc8c0e3fc00f100c0c3033c00cd
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c538t⟩
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  decide +kernel
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 398789217
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f133c40cd0cc0f3000c0c30f0c3f30
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30f003cc0c0c30c38f0e0cc8c0ef03bf0e
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 398949217
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340f10334ccd0cc0f3000c0c30f0c3f30
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30f003cc0c0c30c38f0e33c8c0ef03bf0e
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 399109257
noncomputable def c541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30cc8c0ec00c0f100c0c300c300cd
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c541t⟩
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  decide +kernel
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 399109297
noncomputable def c542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc3030f0c3c00cc0e3c3b303033430c03c433000c0c303cc0332
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c542t⟩
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  decide +kernel
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 399109337
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3330f0033038f0ecc0c0f10334f3000c0c300c30332
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 399109357
noncomputable def c544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3230c800d00c40f10334c0c0c30f3000c0c300030f0c
noncomputable def c544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc33c0ff03c30cc03f00cf0e3cc8c0ec00f303
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c544t⟩
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tl.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tr.values = true := by
  decide +kernel
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 399109377
noncomputable def c545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80f1033400c00c0c303cc030c
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330cf03c30cc033038f0ec00f303
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c545t⟩
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tl.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 1) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 399109397
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30ccc3c00cf0e000f3030cc80f10334f3000c0c300c30c0e
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 399109437
noncomputable def c547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc33f0cc0e0f34332c00c33c03c4cf000c0c303fc00cd
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c547t⟩
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  decide +kernel
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 399109457
noncomputable def c548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd333433c03c4cf10cc0f3000c0c30f0c3f30
noncomputable def c548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c3330f003cc0c0c30c38f0e0cc8c0ef03bf0e
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c548t⟩
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tl.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tr.values = true := by
  decide +kernel
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 399109497
noncomputable def c549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30cc8c0ec00c0f100c0c300cf00cd
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c549t⟩
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  decide +kernel
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 399109557
noncomputable def c550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c3330f0033038f0ecc0c0f10334f3000c0c300cf0332
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c550t⟩
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  decide +kernel
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 399109597
noncomputable def c551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc3030f0c3c00cc0e3c3b303033433c03c433000c0c303cc0332
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c551t⟩
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  decide +kernel
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 2959429217
noncomputable def c552tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcbcd85400000032810000c38ca040000113615541e00526a0002cd979a8000000006000004d87180000a00226a1507cd979a8
noncomputable def c552tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ea832f363d2aa00a4d8f5ea8029363d2aa0cbcd8f4aa832f37b17aa0044dec4aa802937b17aa00a4dec5ea832f37b1
noncomputable def c552tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732293052337) c552tll c552tlr
noncomputable def c552trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1507801454e015579b2f0a0f55e6cbc2541e0021538055526cbc2000179b0e08002800050e000b361d43a0f5526cbc2
noncomputable def c552trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20f55e6c85f83d4000294e0f5226c85f83d549b217c0555e6c81f0154000100c055226c81f015549b207e0f50000a23
noncomputable def c552tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1445203637582) c552trl c552trr
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 36094850) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1365c00a32f30526044ef36526c44d800226c38000), (unpackWindows 7 3 5 0xf540aa82a0f83d402a80028000), c552t⟩
theorem c552tll_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tll.values = true := by
  decide +kernel
theorem c552tlr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tlr.values = true := by
  decide +kernel
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732293052337) c552tll c552tlr (by decide +kernel) c552tll_closed c552tlr_closed
theorem c552trl_closed : every (GhostNGram.checkLocal c552M c552S 2) c552trl.values = true := by
  decide +kernel
theorem c552trr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552trr.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 2) c552tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1445203637582) c552trl c552trr (by decide +kernel) c552trl_closed c552trr_closed
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 2) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 36094850) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 5519429217
noncomputable def c553tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf030cc033303ccc0f030000c0c0300c0c00330
noncomputable def c553tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3320c3340ccd0f33403f10c3c40cf10f3c400cd
noncomputable def c553tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c553tll c553tlr
noncomputable def c553trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0030f33b00033000cf30e3c038030e0cc3830ce
noncomputable def c553trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30f3330fccc33003c0cc3c030cc0c3f030f0cc3
noncomputable def c553tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 195) c553trl c553trr
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0x3c3300), c553t⟩
theorem c553tll_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tll.values = true := by
  decide +kernel
theorem c553tlr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tlr.values = true := by
  decide +kernel
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c553tll c553tlr (by decide +kernel) c553tll_closed c553tlr_closed
theorem c553trl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trl.values = true := by
  decide +kernel
theorem c553trr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553trr.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 195) c553trl c553trr (by decide +kernel) c553trl_closed c553trr_closed
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 2) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 8079429217
noncomputable def c554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3f0c3c03f0033c38ccecc0c3320fc40cd03c003030c0f3003c4c0e
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c554t⟩
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  decide +kernel
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 15759429217
noncomputable def c555tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32810000c38ca0405ceafaba80001abcaee00556af2bf05562006aea0002eafaba8000000006000005d87180000a0022ea1558eafaba8
noncomputable def c555tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22ec3820001abb0e08aaa83576452aab7d5d914002df576652aaa045e2c4aaa83578b10000045d8540005f57615000b795f2a4aaadf578b1
noncomputable def c555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98923137) c555tll c555tlr
noncomputable def c555trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5522eca9f0155abb2a7d558801a55e5563abe9578055000040355620021578002eaf255e000b761d4380006aec7160155abb395805ceaf255e
noncomputable def c555trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b150357d6bac557d5f5ac0555f57d4b2e557d5f52eb150000d6b2ab97d5e4cc0550357d4b001c0d5e4ccaae0357933001d7d5e4ccb950357d4b
noncomputable def c555tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2960574647587) c555trl c555trr
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1abe800d5f5706ae045f5796aec45d80022ec38000), (unpackWindows 6 3 5 0x5c9555556202a80028000), c555t⟩
theorem c555tll_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tll.values = true := by
  decide +kernel
theorem c555tlr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tlr.values = true := by
  decide +kernel
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98923137) c555tll c555tlr (by decide +kernel) c555tll_closed c555tlr_closed
theorem c555trl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trl.values = true := by
  decide +kernel
theorem c555trr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trr.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2960574647587) c555trl c555trr (by decide +kernel) c555trl_closed c555trr_closed
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 2) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 20879429217
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd0cc80f10fc40cd03c0cf000c0c303cc0ff0
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff3c3c0ff33fc00f3033c38cce3f3b0c3
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 22159429217
noncomputable def c557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcd3337cf103c4cf10fc4f30fcc3c3000c0c300cc00f0
noncomputable def c557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303fccfc0c3c00f303c30cf0efc3bc0e0cc8c0e0c38cce
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c557t⟩
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tl.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tr.values = true := by
  decide +kernel
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 399589217
noncomputable def c558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303c30cc0e3c3b00303c40cd00c0c303cc0332
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c558t⟩
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  decide +kernel
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 399749217
noncomputable def c559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30f3c3c00cc0e3c3b30303c80cd0cc8f3000c0c3003c43f2
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c559t⟩
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  decide +kernel
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 399909217
noncomputable def c560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3c30f0033038f0ecc0c0f1033433000c0c303cc0332
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c560t⟩
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  decide +kernel
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 396877217
noncomputable def c561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303c30cf0ec00c30303c40cd00c0c303cc0c0e
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c561t⟩
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  decide +kernel
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 399453277
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c7cf103c4cccf3330f13030cf0f3c0c3000c3030f0c3c0c
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c00cc0ec0cb00ef03b3fd3ff7cfdc3f4cfd0ff7ffd
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 399933277
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc80f203c40fdc0c8c0c0c3033000c0c303cc0f0c
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0f0c3330c3c33c3b0030fcb3f2303b303
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 2956893537
noncomputable def c564tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc3c3f00cfc333f000fc303f0000c03030cc0c0c3f0
noncomputable def c564tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303ccffc0fff0fffc3cff003fc30ff033fc03ff0
noncomputable def c564tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c564tlll c564tllr
noncomputable def c564tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333fc00ff303fc0cff3c0fc003f300fc303f030fc
noncomputable def c564tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fffc0fff33ffc3fff0cffcfcff00ffcc3ff3cffc
noncomputable def c564tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c564tlrl c564tlrr
noncomputable def c564tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208956) c564tll c564tlr
noncomputable def c564trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff10ffc73ff13ffc4cff1c03c40ff1c3fc7cff1
noncomputable def c564trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cffd03ff70ffd33ff7c0fd003f700fd303f703fd
noncomputable def c564trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c564trll c564trlr
noncomputable def c564trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fceccf38f3cefcf38300ecfff4fffdffff433ce
noncomputable def c564trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfcf30f3fc3cf33f3cc0cf3ff3bffce3000fc0cf
noncomputable def c564trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c564trrl c564trrr
noncomputable def c564tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c564trl c564trr
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c564t⟩
theorem c564tlll_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tlll.values = true := by
  decide +kernel
theorem c564tllr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tllr.values = true := by
  decide +kernel
theorem c564tll_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c564tlll c564tllr (by decide +kernel) c564tlll_closed c564tllr_closed
theorem c564tlrl_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tlrl.values = true := by
  decide +kernel
theorem c564tlrr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tlrr.values = true := by
  decide +kernel
theorem c564tlr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c564tlrl c564tlrr (by decide +kernel) c564tlrl_closed c564tlrr_closed
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208956) c564tll c564tlr (by decide +kernel) c564tll_closed c564tlr_closed
theorem c564trll_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trll.values = true := by
  decide +kernel
theorem c564trlr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trlr.values = true := by
  decide +kernel
theorem c564trl_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c564trll c564trlr (by decide +kernel) c564trll_closed c564trlr_closed
theorem c564trrl_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trrl.values = true := by
  decide +kernel
theorem c564trrr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trrr.values = true := by
  decide +kernel
theorem c564trr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c564trrl c564trrr (by decide +kernel) c564trrl_closed c564trrr_closed
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c564trl c564trr (by decide +kernel) c564trl_closed c564trr_closed
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 2) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c565M : Machine 4 := unpackMachine4 4236893537
noncomputable def c565tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a9d34ceac32ac8016aa87332005aaa1cccd933aa82ab364ceaa32acd933aa82ab2005aaa1ccccd33aa82ab334ceaa32accd33aa8000a001aaa00000000180000064cc6000004d33180000b34ceaa0002d933aa8
noncomputable def c565tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5502c99c4539899a67118e626699c4565499a671000026699c4015499a671199526699c4731c005aac0aa70016ab0ca9c005aac32a75933ab0731d34ceac0aa75933ab0731d64ceac000000c99c4
noncomputable def c565tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3480883509936) c565tlll c565tllr
noncomputable def c565tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32a8d9334d4002364cd350aa8d9334d4caa334cd350008cd334d42aa334cd351cc8cd334d4caa264cd35000899334d42aa264cd3518e602c99c466540b267114e602c99c400220019351cc899334d4
noncomputable def c565tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x199502d5cb901540b572e559502d5cb9539899d72e55952675cb9665499d72e58e62675cb9000099d6254000266328100000356255cc880164d42aa200593532a880164d40000000ca040552675cb9
noncomputable def c565tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1978060190932) c565tlrl c565tlrr
noncomputable def c565tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1483108817348) c565tll c565tlr
noncomputable def c565trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a9c0019898002cd3350e000b64cd438002800050e53980b563958e602d58e5000a64cd43959502d58e5639899d639405502d58e5665499d63958e602d5cb9015499d639559526758e5539899d639599502d58e5
noncomputable def c565trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x32ac9933556731c0059898aac99335562a9c005989b2a75933626731d64cd89b2a70016626731d34cd898aa74d33626ca9d34cd89b2a71933626731c0019898aa71933626731c64cd898aa75933626
noncomputable def c565trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3480802584102) c565trll c565trlr
noncomputable def c565trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x199500c974f01540325d3d59500c974f53980002c6dccc801655601540000c0d8e60000b1b2ab2005955b2acd933556733364cd559ccccd335562ab334cd55b2accd335562ab364cd55b2ac8016556
noncomputable def c565trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x18e60000b5b66540002d6d4e60000b5b63980b25d3d99502c974f53980b25d3d5950000b5b01540b25d3d4e6266974f639899a5d3d595266974f63980325d3c055266974f665499a5d3d59502c974f
noncomputable def c565trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1436130514767) c565trrl c565trrr
noncomputable def c565tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1979066824022) c565trl c565trr
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1436132662457) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x16b26734ccc9982c94cd203240030000), (unpackWindows 13 3 5 0x3999cab25565cc7654e2a9cc7314e6332a565402a80028000), c565t⟩
theorem c565tlll_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tlll.values = true := by
  decide +kernel
theorem c565tllr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tllr.values = true := by
  decide +kernel
theorem c565tll_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3480883509936) c565tlll c565tllr (by decide +kernel) c565tlll_closed c565tllr_closed
theorem c565tlrl_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tlrl.values = true := by
  decide +kernel
theorem c565tlrr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tlrr.values = true := by
  decide +kernel
theorem c565tlr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1978060190932) c565tlrl c565tlrr (by decide +kernel) c565tlrl_closed c565tlrr_closed
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1483108817348) c565tll c565tlr (by decide +kernel) c565tll_closed c565tlr_closed
theorem c565trll_closed : every (GhostNGram.checkLocal c565M c565S 2) c565trll.values = true := by
  decide +kernel
theorem c565trlr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565trlr.values = true := by
  decide +kernel
theorem c565trl_closed : every (GhostNGram.checkLocal c565M c565S 2) c565trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3480802584102) c565trll c565trlr (by decide +kernel) c565trll_closed c565trlr_closed
theorem c565trrl_closed : every (GhostNGram.checkLocal c565M c565S 2) c565trrl.values = true := by
  decide +kernel
theorem c565trrr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565trrr.values = true := by
  decide +kernel
theorem c565trr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1436130514767) c565trrl c565trrr (by decide +kernel) c565trrl_closed c565trrr_closed
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1979066824022) c565trl c565trr (by decide +kernel) c565trl_closed c565trr_closed
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 2) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1436132662457) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 15756893537
noncomputable def c566tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff00c0f333f003fc03ff03c0c003f0000c03030cc0c033f0
noncomputable def c566tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333fc3cff003fc30ff033fc0c3f330fc3c0f000fc303f0f0fc
noncomputable def c566tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208956) c566tll c566tlr
noncomputable def c566trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fdcc3f7303d003f4c0fd3fff000f133ff03ffccfff00ff1
noncomputable def c566trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ffcc003303fcc3ff0c03833ce03ff4cffdcfff43fce
noncomputable def c566tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c566trl c566trr
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4092) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c566t⟩
theorem c566tll_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tll.values = true := by
  decide +kernel
theorem c566tlr_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tlr.values = true := by
  decide +kernel
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208956) c566tll c566tlr (by decide +kernel) c566tll_closed c566tlr_closed
theorem c566trl_closed : every (GhostNGram.checkLocal c566M c566S 2) c566trl.values = true := by
  decide +kernel
theorem c566trr_closed : every (GhostNGram.checkLocal c566M c566S 2) c566trr.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c566trl c566trr (by decide +kernel) c566trl_closed c566trr_closed
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 2) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4092) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 17036893537
noncomputable def c567tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7b1f34ceac0002d933aa82a9f34ceac00028006aa8000000006000001933180000134cc600002cd33aa8
noncomputable def c567tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2ab264cd35000880064d4002264cd35000000c99c47b1f64ceac0aa78016ab07b1e005aac000026699c4
noncomputable def c567tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732251241136) c567tlll c567tllr
noncomputable def c567tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7b320059351eccd9334d42ab20059350008d9334d4002334cd350aaccd334d47b3334cd350aacd9334d4
noncomputable def c567tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x35625400000032810000998ca054f602c99e453d899a67918f626699e401540b267918f602c99e4
noncomputable def c567tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22857292260) c567tlrl c567tlrr
noncomputable def c567tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2116505777364) c567tll c567tlr
noncomputable def c567trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa64cd4398f602d5cbd000a000143805502d5cbd015499d72f54f62675cbd63d899d72f54f602d5cbd
noncomputable def c567trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a9f64cd898aa7cd336267b1f34cd898aa79933626000b64cd438aa780066267b1e0019899ec79933626
noncomputable def c567trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 752039182) c567trll c567trlr
noncomputable def c567trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x63d80002d6d8f602c97cf53d80002d6c05502c97cf53d899a5f3d8f626697cf53d80b25f3d8f600c97cf01540325f3d4f600c97cf53d80002c6caa780166267b1e0059898055000030363d80002c6c05526697cf
noncomputable def c567tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2115230709286) c567trl c567trr
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40327317) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x16b26734ccc9982c94cd203240030000), (unpackWindows 7 3 5 0xf63caa7b1ec53d802a80028000), c567t⟩
theorem c567tlll_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tlll.values = true := by
  decide +kernel
theorem c567tllr_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tllr.values = true := by
  decide +kernel
theorem c567tll_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732251241136) c567tlll c567tllr (by decide +kernel) c567tlll_closed c567tllr_closed
theorem c567tlrl_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tlrl.values = true := by
  decide +kernel
theorem c567tlrr_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tlrr.values = true := by
  decide +kernel
theorem c567tlr_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22857292260) c567tlrl c567tlrr (by decide +kernel) c567tlrl_closed c567tlrr_closed
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2116505777364) c567tll c567tlr (by decide +kernel) c567tll_closed c567tlr_closed
theorem c567trll_closed : every (GhostNGram.checkLocal c567M c567S 2) c567trll.values = true := by
  decide +kernel
theorem c567trlr_closed : every (GhostNGram.checkLocal c567M c567S 2) c567trlr.values = true := by
  decide +kernel
theorem c567trl_closed : every (GhostNGram.checkLocal c567M c567S 2) c567trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 752039182) c567trll c567trlr (by decide +kernel) c567trll_closed c567trlr_closed
theorem c567trr_closed : every (GhostNGram.checkLocal c567M c567S 2) c567trr.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2115230709286) c567trl c567trr (by decide +kernel) c567trl_closed c567trr_closed
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 2) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40327317) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 11916893577
noncomputable def c568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0ce000f00303c40fd00c0c3030f0c0e
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c568t⟩
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  decide +kernel
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 24716893577
noncomputable def c569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4f3c03c4f3000c0c300cc0c3c
noncomputable def c569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff0c300ff3033c380cec00c0c3
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c569t⟩
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tl.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tr.values = true := by
  decide +kernel
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 10638341217
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30f7c3d03f7c3100c0c30f0c00f1
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f003303fc0ef00800e3038003
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 11918341217
noncomputable def c571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3df0f7c3100c0c30f0c00f1
noncomputable def c571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c003f3f7c02303b003
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c571t⟩
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tl.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tr.values = true := by
  decide +kernel
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 23438341217
noncomputable def c572tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7f3103c7cf13cc3f3000c0c30f0c3c31
noncomputable def c572tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc2f00bf020308cfd3cf7f3d03f7cfd
noncomputable def c572tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c572tll c572tlr
noncomputable def c572trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303333bccec00ff0e303bc0e3c380ce
noncomputable def c572trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcc3fc30c03fc0ffc3f
noncomputable def c572tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c572trl c572trr
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c572t⟩
theorem c572tll_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tll.values = true := by
  decide +kernel
theorem c572tlr_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tlr.values = true := by
  decide +kernel
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c572tll c572tlr (by decide +kernel) c572tll_closed c572tlr_closed
theorem c572trl_closed : every (GhostNGram.checkLocal c572M c572S 1) c572trl.values = true := by
  decide +kernel
theorem c572trr_closed : every (GhostNGram.checkLocal c572M c572S 1) c572trr.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c572trl c572trr (by decide +kernel) c572trl_closed c572trr_closed
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 399461337
noncomputable def c573tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0f4ff31003c4fc313ff30f0313ccc4fccc0fc30f0cc0303000300c0c03c300cc30f3cc
noncomputable def c573tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf033300cc3030f03bfff20c038c003ff3cbff32fc3cbfc32003f7f032fcccbf3f2
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15421) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c573t⟩
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tl.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tr.values = true := by
  decide +kernel
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 2) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15421) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 399461357
noncomputable def c574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f40f133c7cf13333ccc00c0c30f0c3c31
noncomputable def c574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00fc32303bc0e03f4cfd0cf4f3dfcf7cfd
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c574t⟩
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tl.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tr.values = true := by
  decide +kernel
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 399461377
noncomputable def c575tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cc3ccc3f3303c333f030000c030303c0c03330
noncomputable def c575tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf33d3c0f7f03d0ccf7f0f1fc0c400f13c3c4303d
noncomputable def c575tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c575tll c575tlr
noncomputable def c575trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0320f3f4fcfdff3f7f0fd003f430fd3c3f40cfd
noncomputable def c575trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf030fc0033030ff30efc038330e3cc38c003
noncomputable def c575tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c575trl c575trr
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c575t⟩
theorem c575tll_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tll.values = true := by
  decide +kernel
theorem c575tlr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tlr.values = true := by
  decide +kernel
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c575tll c575tlr (by decide +kernel) c575tll_closed c575tlr_closed
theorem c575trl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trl.values = true := by
  decide +kernel
theorem c575trr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trr.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c575trl c575trr (by decide +kernel) c575trl_closed c575trr_closed
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 2) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 399461557
noncomputable def c576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f130f4cfc00c0c30f0c3cfc
noncomputable def c576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00fc323038ffd33f7cfd0ff7ffd
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c576t⟩
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tl.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tr.values = true := by
  decide +kernel
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 10639941217
noncomputable def c577tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1ffc7c31fcc40f10cc0f3000c0c30f0c3f30
noncomputable def c577tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf32fcc8c32f0c833203f4cfdf0f4f3dfcf7cfd
noncomputable def c577tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c577tll c577tlr
noncomputable def c577trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303030fcceff3b0030c38f0effc8c0ef03bf0e
noncomputable def c577trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33f3cfcc3c0cf0f0f3c3c03f0cf
noncomputable def c577tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c577trl c577trr
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c577t⟩
theorem c577tll_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tll.values = true := by
  decide +kernel
theorem c577tlr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tlr.values = true := by
  decide +kernel
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c577tll c577tlr (by decide +kernel) c577tll_closed c577tlr_closed
theorem c577trl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577trl.values = true := by
  decide +kernel
theorem c577trr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577trr.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c577trl c577trr (by decide +kernel) c577trl_closed c577trr_closed
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 11919941217
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3cbf332ffccbf0320f0f400fdff0c800f13ccc4ff313c0c400300c0c03c303f0c4303d
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff3cfccf3cf3c3f0f0303c330f3c33cc3033000ccc030f03bf3f2fffc8300e0000ccf03
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261362) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 2) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261362) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 23439941217
noncomputable def c579tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc4c3dfcc40f1f3c4f30fcc3c3000c0c300cc3c31
noncomputable def c579tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f23fcbf3233cbcf233f7cfd3cf7f3d03f7c32
noncomputable def c579tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c579tll c579tlr
noncomputable def c579trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303c30cfceff3b003fc3bcce303bc0e3c383ce
noncomputable def c579trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcff0fff3ff03ff0ffcf0f03fccfccff
noncomputable def c579tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c579trl c579trr
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c579t⟩
theorem c579tll_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tll.values = true := by
  decide +kernel
theorem c579tlr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tlr.values = true := by
  decide +kernel
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c579tll c579tlr (by decide +kernel) c579tll_closed c579tlr_closed
theorem c579trl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579trl.values = true := by
  decide +kernel
theorem c579trr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579trr.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c579trl c579trr (by decide +kernel) c579trl_closed c579trr_closed
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 9356917397
noncomputable def c580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303cc0e000f00303c403d00c0c3000300fd
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c580t⟩
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  decide +kernel
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 9356917597
noncomputable def c581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e03c403d03f4f3000c0c300cc003c
noncomputable def c581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3f0c3303cf03c00cc03cc0c0c3
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c581t⟩
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tl.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tr.values = true := by
  decide +kernel
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 11916917217
noncomputable def c582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f000f003003c0fd00c0c3003c4c0e
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c582t⟩
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  decide +kernel
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 18316917377
noncomputable def c583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0330fcc0e000f00303c40fd00c0c30303000e
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c583t⟩
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  decide +kernel
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 23437877217
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30380fd0308f3000c0c300cc00f1
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cff0c3033b003cc0c03f
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 23438357217
noncomputable def c585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c380c230380f100c0c303cc00fd
noncomputable def c585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cff0c3c00c303cc0c03f
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c585t⟩
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tl.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tr.values = true := by
  decide +kernel
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 23439957217
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e03f40f23038f3000c0c300cc00f1
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f00fcc3f0cfc3c3c00f303c30f3c3
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 24716917217
noncomputable def c587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcc3f3cfc3c3cc0f0c3cf0cf0e03f4c0e3cc003030c033003c7003
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c587t⟩
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  decide +kernel
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 2957253217
noncomputable def c588tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab200002e8400000032810001378ca0400001137950158042f300c53000028100000000600000226f180000a00226c21730000281
noncomputable def c588tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x158044e0fc05a810b6660158000100cb56000882f642e0000c08002800060e2b200021734a628000302b98a0000c08002a26f60e
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 706190001) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x11344de042c0040000), (unpackWindows 11 3 5 0xc85c05ad5902d5802b217318a6b98a53140028000), c588t⟩
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tl.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tr.values = true := by
  decide +kernel
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 2) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 706190001) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 2957413217
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2b2000217340000113795ab200002e84002a179ab10158042f300000000328100000000600000226f180000a00226c00004de3281
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x56011383f016a042d99805600004032d5800220bc002800060eb98c0000c0a1730000302642e0000c08002a26f60e
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 851208831746) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x11344de042c0040000), (unpackWindows 10 3 5 0x190b80b5ab205ab005642e6b98c63180028000), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 2) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 851208831746) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 2957573217
noncomputable def c590tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f76226fdc02dd8042f702f76010bdc02dd889bf7000028008ab00000000060000022af18064320022660056010bdc0
noncomputable def c590tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16f37eeec4b7ba17bbb1bdee85eeec4002a17bbb10001578ca040000115795bb20000328405ba17bbb1
noncomputable def c590tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c590tll c590tlr
noncomputable def c590trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb7b810b66e000a0001838002a2af60e016e042d9baec801137e5bdef37eeec6ec800085cd2b20002175590c8000302
noncomputable def c590trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15804560fef76000882fbdd8044e0fc05600004032dee89bd9baf7ba26f66e864c000100cb76000882f
noncomputable def c590tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262968280686) c590trl c590trr
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789147794353) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x454089a2af44de042c0040000), (unpackWindows 10 3 5 0x190cdef72dee02deec85eec2dd802b00028000), c590t⟩
theorem c590tll_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tll.values = true := by
  decide +kernel
theorem c590tlr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tlr.values = true := by
  decide +kernel
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c590tll c590tlr (by decide +kernel) c590tll_closed c590tlr_closed
theorem c590trl_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trl.values = true := by
  decide +kernel
theorem c590trr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trr.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262968280686) c590trl c590trr (by decide +kernel) c590trl_closed c590trr_closed
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 2) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789147794353) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 2958053217
noncomputable def c591tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16e67eeec4b7b99fbbb1bb2000032840000115795bb200002664002a17bbb10000000ca04b7600cfdc0bdd8033f7000028008ab00000000060000022af1800158042f70000055e3281
noncomputable def c591tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbdd8001a0fc056011583f0158000100cb7b80cf66ebdee033d9b8b76000882f000a8abd83990c8000302000a000183aec800067e5bb200019f34ac800085d564260000c0805b810b66e
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3262994430897) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x45515780cf021600200030000), (unpackWindows 9 3 5 0x5ef72dee02deec85eec2dd802b00028000), c591t⟩
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 2) c591tl.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 2) c591tr.values = true := by
  decide +kernel
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 2) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3262994430897) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 2958373217
noncomputable def c592tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2a17dcb12b2400217759280000a9984200002a665080000a99cb24000368400000032810001778ca040028008bb00000000060000022ef1800158042fb200000117795
noncomputable def c592tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x64a0001a15f2c9000686f0158045e4fe10800068579420001a15c05c810b6760158000100c002800060e942a0000c0992d8000302000a8bbd838b96000892f
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2270561305346) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x11745de042c0040000), (unpackWindows 9 3 5 0xb9cb24c94250842102e5802b00028000), c592t⟩
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 2) c592tl.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 2) c592tr.values = true := by
  decide +kernel
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 2) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2270561305346) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 2958853217
noncomputable def c593tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xab200002e8400000032810001378ca0400001137950158042f300e53800028100000000600000226f180000a00226c21738000281
noncomputable def c593tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x158044e0fc05a810b6660158000100cb56000882f642e0000e08002800060e2b200021734a728000382b9ca0000e08002a26f60e
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 706190001) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x11344de042c0040000), (unpackWindows 11 3 5 0xc85c05ad5902d5802b21739ca7b9ca53940028000), c593t⟩
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 2) c593tl.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 2) c593tr.values = true := by
  decide +kernel
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 2) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 706190001) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 2959013217
noncomputable def c594tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2b2000217340000113795ab200002e84002a179ab10158042f300000000328100000000600000226f180000a00226c00004de3281
noncomputable def c594tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x56011383f016a042d99805600004032d5800220bc002800060eb9ce0000e0a1738000382642e0000e08002a26f60e
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 993076970370) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x11344de042c0040000), (unpackWindows 10 3 5 0x190b80b5ab205ab005642e7b9ce739c0028000), c594t⟩
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tl.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 2) c594tr.values = true := by
  decide +kernel
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 2) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 993076970370) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 2959653217
noncomputable def c595tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ec80000281bdd803bf700b760013dc0bdd8004f700056010bdc00000000060000022af180000a0022ac0b7600efdc0
noncomputable def c595tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f7b9dfbbb1000a85eeec405b9dfbbb12dee77eeec6ec8000099d0001578ca06ec8000779500000455e56ec80000ca1
noncomputable def c595tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c595tll c595tlr
noncomputable def c595trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5b810b66e64320000e08002800060e000a8abd83aec800077e52dee09eeec6f7b827bbb12b2000217559028000382
noncomputable def c595trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbdd8000213ef76000783f015804560fc0560000403bdee03bd9b8b7b801366ebdee004d9b8b76000882f
noncomputable def c595tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789067003502) c595trl c595trr
noncomputable def c595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24564448177) c595tl c595tr
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x22a004d15780ef021600200038000), (unpackWindows 9 3 5 0x5ef72dee02deec85eec2dd802b00028000), c595t⟩
theorem c595tll_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tll.values = true := by
  decide +kernel
theorem c595tlr_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tlr.values = true := by
  decide +kernel
theorem c595tl_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c595tll c595tlr (by decide +kernel) c595tll_closed c595tlr_closed
theorem c595trl_closed : every (GhostNGram.checkLocal c595M c595S 2) c595trl.values = true := by
  decide +kernel
theorem c595trr_closed : every (GhostNGram.checkLocal c595M c595S 2) c595trr.values = true := by
  decide +kernel
theorem c595tr_closed : every (GhostNGram.checkLocal c595M c595S 2) c595tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789067003502) c595trl c595trr (by decide +kernel) c595trl_closed c595trr_closed
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 2) c595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24564448177) c595tl c595tr (by decide +kernel) c595tl_closed c595tr_closed
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 2959813217
noncomputable def c596tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa85f72c4ac900085dd0001778ca040000117795cb24000368650a0000281a4280000a040028008bb00000000060000022ef1800158042fb200000003281
noncomputable def c596tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2e5800224bc056011793f0158000100d9280000a1f8520000287e90a0007816cb24001e1b8002a2ef60e64b60000e08002800060e9428001e05805c810b676
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2285593691010) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x11745de042c0040000), (unpackWindows 10 3 5 0x5cd2149429964a14832502e5802b00028000), c596t⟩
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tl.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 2) c596tr.values = true := by
  decide +kernel
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 2) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2285593691010) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 2959973217
noncomputable def c597tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x19f602bdfc9000a85f72c4b9602bdfc964a00002a740005de32810000045de572c90000da1fb240000a07ec90015ec00158042fb200028008bb00000000060000022ef180cb240057b000000003281
noncomputable def c597tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3ec9000786f67d8000255f2c9000786f2e5800224bf2c90007817fb24001e05c056011793ffb3e00559d805c810b676cb3e00559d8002800060e648a0000e0992d8000382000a8bbd8380560000403
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 741150328285) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x8b801545de042c0040000), (unpackWindows 10 3 5 0x3ecfe59f0173f64b2c933ec2e5802b00028000), c597t⟩
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tl.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 2) c597tr.values = true := by
  decide +kernel
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 2) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 741150328285) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 4236933217
noncomputable def c598tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6226b7ade818862deb7a09a18b7ade80a89adeb7a0000a0019e80002adeb7a00000000060000019eb1800000b7ac600a862deb7a0
noncomputable def c598tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9a180041e82689c1eb7a02a180041e8188600107a09a1907ade80a89c1eb7a0000b07ade80a8641eb7a0621907ade81889c1eb7a0
noncomputable def c598tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2648298141600) c598tlll c598tllr
noncomputable def c598tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x150083e6c40543d6f9b14310f5be6c51343d6f9b10000f58ca0400000cf59562260041e8268980107a00000000ca040003d6f595
noncomputable def c598tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x299eb40e4310083d735134020f5cd000a00010391343d6f5cd44d0083e6c40543d6f5cd4310f5bd734054020f5cd
noncomputable def c598tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1152127138225) c598tlrl c598tlrr
noncomputable def c598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724104710048) c598tll c598tlr
noncomputable def c598trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9a2667ad0fa68619eb43e2a2667ad0f988999eb43e9a1800190f8a8619eb43e000b07ad038a86000643e621800190f988619eb43e
noncomputable def c598trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa89c1eb43e2a1907ad0f988641eb43e9a1907ad0f9889adeb43e6218b7ad0fa6862deb43e2a26b7ad0fa689adeb43e
noncomputable def c598trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723213268030) c598trll c598trlr
noncomputable def c598trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x150033d8be689801043e01500000c0d0c4000081b9a1800410f8a89801043e9a2707ad0f8a86001043e621800410f9889801043e
noncomputable def c598trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x113400008434310083d8bd134020f62f4310000210d1343d6f62f44d0033d8bc0543d6f62f4310f5bd8bc054020f62f
noncomputable def c598trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1152125826607) c598trrl c598trrr
noncomputable def c598tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1686246437950) c598trl c598trr
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 719238158) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x10041ef5bc067c1eb5bd667ac0030000), (unpackWindows 11 3 5 0x1344d88995139a18c430a862268431002a00028000), c598t⟩
theorem c598tlll_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tlll.values = true := by
  decide +kernel
theorem c598tllr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tllr.values = true := by
  decide +kernel
theorem c598tll_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2648298141600) c598tlll c598tllr (by decide +kernel) c598tlll_closed c598tllr_closed
theorem c598tlrl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tlrl.values = true := by
  decide +kernel
theorem c598tlrr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tlrr.values = true := by
  decide +kernel
theorem c598tlr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1152127138225) c598tlrl c598tlrr (by decide +kernel) c598tlrl_closed c598tlrr_closed
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724104710048) c598tll c598tlr (by decide +kernel) c598tll_closed c598tlr_closed
theorem c598trll_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trll.values = true := by
  decide +kernel
theorem c598trlr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trlr.values = true := by
  decide +kernel
theorem c598trl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723213268030) c598trll c598trlr (by decide +kernel) c598trll_closed c598trlr_closed
theorem c598trrl_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trrl.values = true := by
  decide +kernel
theorem c598trrr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trrr.values = true := by
  decide +kernel
theorem c598trr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1152125826607) c598trrl c598trrr (by decide +kernel) c598trrl_closed c598trrr_closed
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 2) c598tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1686246437950) c598trl c598trr (by decide +kernel) c598trl_closed c598trr_closed
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 2) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 719238158) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 5516933217
noncomputable def c599tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xba2f28b6281cabca2d8a072aed8b6280002ca2d8a02a2f28b6280002b62d8a02a2ed8b6280000362d180000000006000001a2d180000a001a282e8bb62d8a0
noncomputable def c599tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x729c004aaa00000003281729d28b6aa0a870012aa8ba1c004aaa1ca7362daa82a1d28b6aa0a87362daa8ba2e004a281cab80128a0ba1cd8b6aa2e874a2daa8
noncomputable def c599tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724641589408) c599tlll c599tllr
noncomputable def c599tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x43940956ee54e50255bb901500956ee51740255bb955d00956ee557445b5bb9439516d6ee405445b5bb900000345a5400045b169545d116d6ee54e545b5bb9
noncomputable def c599tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800040e000a68b503957402516dd43940945b754e502516dd539516c5b7405402516dd45d116c5b7557445b16dd439516c5b7517402516dd
noncomputable def c599tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22621656797) c599tlrl c599tlrr
noncomputable def c599tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73020033) c599tll c599tlr
noncomputable def c599trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a2e004915ae8b80124562a2f28b515ae8bca2d45672af28b5158a8bb62d456ba2ed8b515ae8b9a2d456000b28b5038a8b9a2d45672ae68b5159cabb62d456
noncomputable def c599trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x55d116c5cdd0e545b173753940345cdc05445b173745d116c5cdd17400d173755d00345cdd4e5000091b01500000c0d0e5000091b01500345cdd0e500d1737
noncomputable def c599trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1970182104150) c599trll c599trlr
noncomputable def c599trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x729c68b551ca87362d547729c001951ca871a2d547ba1c68b551d4e502517372a1c001951d574025173701500945cdd174025173743940945cdee870006547
noncomputable def c599trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x10e5000094b5394000252dca7001254745d0000252d574000094b729d28b551ca870012547729cd8b551ca874a2d547ba1d28b551ee870012547
noncomputable def c599trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3197391525191) c599trrl c599trrr
noncomputable def c599tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1435934332727) c599trl c599trr
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727897102) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1204a316c4068ca2d6c5a68b40030000), (unpackWindows 13 3 5 0x3957ba2e545dca75d0e2a1ca7290e52ae845d002a00028000), c599t⟩
theorem c599tlll_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tlll.values = true := by
  decide +kernel
theorem c599tllr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tllr.values = true := by
  decide +kernel
theorem c599tll_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724641589408) c599tlll c599tllr (by decide +kernel) c599tlll_closed c599tllr_closed
theorem c599tlrl_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tlrl.values = true := by
  decide +kernel
theorem c599tlrr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tlrr.values = true := by
  decide +kernel
theorem c599tlr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22621656797) c599tlrl c599tlrr (by decide +kernel) c599tlrl_closed c599tlrr_closed
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73020033) c599tll c599tlr (by decide +kernel) c599tll_closed c599tlr_closed
theorem c599trll_closed : every (GhostNGram.checkLocal c599M c599S 2) c599trll.values = true := by
  decide +kernel
theorem c599trlr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599trlr.values = true := by
  decide +kernel
theorem c599trl_closed : every (GhostNGram.checkLocal c599M c599S 2) c599trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1970182104150) c599trll c599trlr (by decide +kernel) c599trll_closed c599trlr_closed
theorem c599trrl_closed : every (GhostNGram.checkLocal c599M c599S 2) c599trrl.values = true := by
  decide +kernel
theorem c599trrr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599trrr.values = true := by
  decide +kernel
theorem c599trr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3197391525191) c599trrl c599trrr (by decide +kernel) c599trrl_closed c599trrr_closed
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 2) c599tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1435934332727) c599trl c599trr (by decide +kernel) c599trl_closed c599trr_closed
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 2) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727897102) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 8076933217
noncomputable def c600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e0fc40fd30383f000c0c303cc00f1
noncomputable def c600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33f0c33f3b003cc0f3c3
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c600t⟩
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tl.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tr.values = true := by
  decide +kernel
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 9358213217
noncomputable def c601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0bcc20fc40fdf008c313cc4f3000c0c300fc00f1
noncomputable def c601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfcf0f00fcc3f003cc0ccce3038f0e3f3b0c3
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c601t⟩
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tl.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tr.values = true := by
  decide +kernel
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 9358373217
noncomputable def c602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0bcc203f43f100f7c023cc43f030c4f3000c0c3003c00f1
noncomputable def c602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfcc3f00f303cf0fc30f003cc0ccce3038f0e3f3b3c3
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c602t⟩
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tl.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tr.values = true := by
  decide +kernel
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 9359813217
noncomputable def c603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c43f103f4c3100c0c300fc0f31
noncomputable def c603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f00fc33cfceffc8c0e333b003
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c603t⟩
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tl.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tr.values = true := by
  decide +kernel
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 9359973217
noncomputable def c604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfccbcf203f43f10cf7c323cc43f030c4f3000c0c3003c00f1
noncomputable def c604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcfc33f00fcc3cccfc30f003cc0ccce3038f0e3f3b3c3
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c604t⟩
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tl.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tr.values = true := by
  decide +kernel
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 10637253217
noncomputable def c605tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0ccfc00ff00ffc003f0000c03030cc0c033f0
noncomputable def c605tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff400fd303f40ff1003c4c0f130fc4cff1
noncomputable def c605tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c605tll c605tlr
noncomputable def c605trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cecfc08300ecc03b33020c00b30020cc083f02
noncomputable def c605trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3cc0cf30f3cc003ccf383fcecff38c00f
noncomputable def c605tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c605trl c605trr
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c605t⟩
theorem c605tll_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tll.values = true := by
  decide +kernel
theorem c605tlr_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tlr.values = true := by
  decide +kernel
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c605tll c605tlr (by decide +kernel) c605tll_closed c605tlr_closed
theorem c605trl_closed : every (GhostNGram.checkLocal c605M c605S 2) c605trl.values = true := by
  decide +kernel
theorem c605trr_closed : every (GhostNGram.checkLocal c605M c605S 2) c605trr.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c605trl c605trr (by decide +kernel) c605trl_closed c605trr_closed
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 2) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c606M : Machine 4 := unpackMachine4 10637413217
noncomputable def c606tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8d30b7adf43148adeb7d02d30b7adf40b48adeb7d0c530005a680002adeb7d08d22b7adf40b4c00169a08d22005a68314880169a0000a001a68000000001800000b7ac6000001a6b1802d22005a68234c00169a0
noncomputable def c606tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x291a3d6f5c50000034d65405a3d6f5c50000f5bd6540003d632810001358ca040004d6f595c53169adf40b4c5a6b7d08d3169adf42348da6b7d0000b69adf40b48da6b7d0c52369adf400000003281
noncomputable def c606tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3387703605200) c606tlll c606tllr
noncomputable def c606tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x298a02d38e101680b4e38691a02d38e1a46935be38698a3d6f8e1016935be38698a4d6f8e10168f5be38691a02d35c5a6280b4d71698a4d6f5c5016935bd71691a4d6f5c501680b4d71691a3d6f8e1
noncomputable def c606tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb4c1a6ca228d2269b288b1489a6ca22000a69b288a34c2deca22c530b7b2888b489a6ca22c522b7b2888b48adeca228d22b7b2888002da6b40e000ab7ad0380029a6b40e000ab7b2888b4c2deca22
noncomputable def c606tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089678) c606tlrl c606tlrr
noncomputable def c606tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2854607058373) c606tll c606tlr
noncomputable def c606trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5a00d3c32a46935bf0ca98a4d6fc32a628f5bf0c805a3d6fc32a468f5bf0c805a4d6fc328d3169b288b148da6ca222d3169b2888b48da6ca22c53069b2888002da6ca228d2369b288b14c5a6ca22
noncomputable def c606trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x234c1a6b43ec52269ad0f8b4c1a6b43e2d2269ad0fa34c2deb43ec530b7ad0fa3489a6b43ec522b7ad0f8b48adeb43e8d22b7ad0fa91a02d3c32a628034f0c805a02d3c32a6280b4f0c8b4c2deb43e
noncomputable def c606trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2824478735410) c606trll c606trlr
noncomputable def c606trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x314c001644e2d30005913a34c001644e8d22005913b14c000644e2d22005913b148801644e2d30001913a34c5a6b43ec53169ad0fb148da6b43e2d2369ad0fa348da6b43e2d3169ad0fa34c000644e
noncomputable def c606trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x29840000b5ba6100b4d8be9140000b5b01500b4d8be91400d362fa610034d8be91402d362fa61135bd8bc0544d6f62fa45135bd8be9143d6f62fa6100002c6c0543d6f62fa610f5bd8bc05400d362f
noncomputable def c606trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548579075) c606trrl c606trrr
noncomputable def c606tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3387683157054) c606trl c606trr
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2425610488354) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xb02d301a735bdeb7da6b34d6b7ac0030000), (unpackWindows 11 3 5 0x18a6234c1698a62948d005a62918d225a440028000), c606t⟩
theorem c606tlll_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tlll.values = true := by
  decide +kernel
theorem c606tllr_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tllr.values = true := by
  decide +kernel
theorem c606tll_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3387703605200) c606tlll c606tllr (by decide +kernel) c606tlll_closed c606tllr_closed
theorem c606tlrl_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tlrl.values = true := by
  decide +kernel
theorem c606tlrr_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tlrr.values = true := by
  decide +kernel
theorem c606tlr_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089678) c606tlrl c606tlrr (by decide +kernel) c606tlrl_closed c606tlrr_closed
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2854607058373) c606tll c606tlr (by decide +kernel) c606tll_closed c606tlr_closed
theorem c606trll_closed : every (GhostNGram.checkLocal c606M c606S 2) c606trll.values = true := by
  decide +kernel
theorem c606trlr_closed : every (GhostNGram.checkLocal c606M c606S 2) c606trlr.values = true := by
  decide +kernel
theorem c606trl_closed : every (GhostNGram.checkLocal c606M c606S 2) c606trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2824478735410) c606trll c606trlr (by decide +kernel) c606trll_closed c606trlr_closed
theorem c606trrl_closed : every (GhostNGram.checkLocal c606M c606S 2) c606trrl.values = true := by
  decide +kernel
theorem c606trrr_closed : every (GhostNGram.checkLocal c606M c606S 2) c606trrr.values = true := by
  decide +kernel
theorem c606trr_closed : every (GhostNGram.checkLocal c606M c606S 2) c606trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548579075) c606trrl c606trrr (by decide +kernel) c606trrl_closed c606trrr_closed
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3387683157054) c606trl c606trr (by decide +kernel) c606trl_closed c606trr_closed
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 2) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2425610488354) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 10637573217
noncomputable def c607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30380fd3008f020fc00f100c0c303cc03f1
noncomputable def c607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cfcc0f0c33338fcec00f3c3
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c607t⟩
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  decide +kernel
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 10638053217
noncomputable def c608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc023c083f100f40fd03c03f000c0c303cc00f1
noncomputable def c608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3c3c03f30fc00f3033c38cce3f3b0c3
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c608t⟩
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  decide +kernel
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 10638213217
noncomputable def c609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e3008f0200380f10fc4f3000c0c300fc00fd
noncomputable def c609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3c3c03f30f0c0f3033f38003c00f0c3
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c609t⟩
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tl.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tr.values = true := by
  decide +kernel
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 10638373217
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e0008c023c080f10fc4f3000c0c300fc00fd
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3c00fc03f30fcc0f0c33f38003c00f3c3
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 10639653217
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30380fd30c8f320fc00f100c0c303cc03f1
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cfcc0f0c33338fcec00f3c3
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 10639813217
noncomputable def c612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f23038f3200c8c3203c80f10fc4f3000c0c300fc00fd
noncomputable def c612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3c30f003f00fcc3f303c30cfce0338ccec00f3c3
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c612t⟩
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tl.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tr.values = true := by
  decide +kernel
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 10639973217
noncomputable def c613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc8c0e03f4c320cc83f003c433000c0c303cc03f1
noncomputable def c613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33f3cfc03f30f033c0c3c30f0033338fcecc0f3c3
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c613t⟩
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tl.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tr.values = true := by
  decide +kernel
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 14476933357
noncomputable def c614tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03003f003fc030f0000c030300f0c03cf0
noncomputable def c614tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc73fcc003c73cccccc333f0ccc33333cc
noncomputable def c614tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211980) c614tll c614tlr
noncomputable def c614trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf38300e0f03800fd330f4c33d33cf403fd
noncomputable def c614trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcccff30ffccf033000ccc0330c0cc0ff
noncomputable def c614tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c614trl c614trr
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c614t⟩
theorem c614tll_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tll.values = true := by
  decide +kernel
theorem c614tlr_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tlr.values = true := by
  decide +kernel
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211980) c614tll c614tlr (by decide +kernel) c614tll_closed c614tlr_closed
theorem c614trl_closed : every (GhostNGram.checkLocal c614M c614S 2) c614trl.values = true := by
  decide +kernel
theorem c614trr_closed : every (GhostNGram.checkLocal c614M c614S 2) c614trr.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 2) c614tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c614trl c614trr (by decide +kernel) c614trl_closed c614trr_closed
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 2) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 14476933577
noncomputable def c615tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xad5401e67a005502f99e8aaa2000137005500799e82d5401e67a15a68000b98000a001a6a00001a6f180000000006015a68000180aaa20001230aa880064cc
noncomputable def c615tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5adf33aa92d6b7cceaa4b5a8f33aa9ad6a3cceaa4002df33aa90000034de540028f33aa9ad540be67a000000032810001378ca0405a8f33aa9
noncomputable def c615tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778734377448) c615tll c615tlr
noncomputable def c615trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a807954e2d6a01e5538b550009d46ad54002751805500c9d46aab4005f2d4002800050e2ab4000f2d6aad0003cb52ab4005f2d40029a6f50e
noncomputable def c615trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb5500178e7ad54005e39c05500d38bf2d54000e39eb5500038e701540000c0eaad00006a7016a0be5538b5a82f954ead6a0be5538aad00066a7
noncomputable def c615tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979231405390) c615trl c615trr
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979330734761) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x5f201e400b80d334de00180018000), (unpackWindows 10 3 5 0x2aad155aad6a5ad405ad6aa2d5402a80028000), c615t⟩
theorem c615tll_closed : every (GhostNGram.checkLocal c615M c615S 2) c615tll.values = true := by
  decide +kernel
theorem c615tlr_closed : every (GhostNGram.checkLocal c615M c615S 2) c615tlr.values = true := by
  decide +kernel
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 2) c615tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778734377448) c615tll c615tlr (by decide +kernel) c615tll_closed c615tlr_closed
theorem c615trl_closed : every (GhostNGram.checkLocal c615M c615S 2) c615trl.values = true := by
  decide +kernel
theorem c615trr_closed : every (GhostNGram.checkLocal c615M c615S 2) c615trr.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 2) c615tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979231405390) c615trl c615trr (by decide +kernel) c615trl_closed c615trr_closed
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 2) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979330734761) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 15756933237
noncomputable def c616tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f030fc3c3f00cfc003f0000c03030cc0c303f0
noncomputable def c616tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff00ffc33ff03ffc0cff0fcfc00ff0c3fc3cff0
noncomputable def c616tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c616tlll c616tllr
noncomputable def c616tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3cc00f3303cc30f30c0ccc003000ccc0333c0cc
noncomputable def c616tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f13ff33ffcc003c43fccc3f30cfccf3f333fcc
noncomputable def c616tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c616tlrl c616tlrr
noncomputable def c616tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12) c616tll c616tlr
noncomputable def c616trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfd3ffc7fff1cc0f43ff1c3fc4cff1f3fc73ff1
noncomputable def c616trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffdc3ff4cffdf3ff733fd303f7c0fdcc3f40ffd
noncomputable def c616trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c616trll c616trlr
noncomputable def c616trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fce3cf3bf3ce0ff3833ce3fff7fffd0c03b33ce
noncomputable def c616trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fffc3ff33fffc0fffff38c003303fcc3ff
noncomputable def c616trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c616trrl c616trrr
noncomputable def c616tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212989) c616trl c616trr
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c616t⟩
theorem c616tlll_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tlll.values = true := by
  decide +kernel
theorem c616tllr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tllr.values = true := by
  decide +kernel
theorem c616tll_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c616tlll c616tllr (by decide +kernel) c616tlll_closed c616tllr_closed
theorem c616tlrl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tlrl.values = true := by
  decide +kernel
theorem c616tlrr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tlrr.values = true := by
  decide +kernel
theorem c616tlr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c616tlrl c616tlrr (by decide +kernel) c616tlrl_closed c616tlrr_closed
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12) c616tll c616tlr (by decide +kernel) c616tll_closed c616tlr_closed
theorem c616trll_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trll.values = true := by
  decide +kernel
theorem c616trlr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trlr.values = true := by
  decide +kernel
theorem c616trl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c616trll c616trlr (by decide +kernel) c616trll_closed c616trlr_closed
theorem c616trrl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trrl.values = true := by
  decide +kernel
theorem c616trrr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trrr.values = true := by
  decide +kernel
theorem c616trr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c616trrl c616trrr (by decide +kernel) c616trrl_closed c616trrr_closed
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212989) c616trl c616trr (by decide +kernel) c616trl_closed c616trr_closed
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 2) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 15756933277
noncomputable def c617tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2ab0fabeb01aa68016aa8c41a005aaa3106daafaa82a9b6abeaa1aa6daafaa82a9a005aaa3106beafaa82a9afabeaa1aa6beafaa8000a001aaa0000000018000006abc6000003eaf180000afabeaa0002daafaa8
noncomputable def c617tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x20d555e9c4c015557a71314d555e9c4c562003271314d500c9c4c8354032713218800c9c4cc430005ab00aac0016ac06ab0005ab01aac5aafac0c430fabeb00aac5aafac0c4316abeb0005500c9c4c
noncomputable def c617tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1832943024832) c617tlll c617tllr
noncomputable def c617tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1540b55ed558855f57b5862157d5ed54d555f57b5000157d5e5405555f57b5835557d5ed400055e328186200b27130000000328183540b2713218855e9c4c01540b271314d502c9c4c56200b2713000000d5795
noncomputable def c617tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3109daaf4d52aa76abd355aa9daaf4d56aa6fabd3571099aaf4d52aa6fabd357109beaf4d52aa66abd355aa980064d5c426001935618802d57b583540b55ed558802d57b52aa60019355aa99aaf4d5
noncomputable def c617tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1431569258421) c617tlrl c617tlrr
noncomputable def c617tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1479706319948) c617tll c617tlr
noncomputable def c617trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb6abd4380029aaf50e000afabd43a18802d56e183540b55b8558802d56e1000a000143805502d56e1562157d5b8618855f56e1535557d5b85aa980164d5c426005935405555f56e1835557d5b854d502d56e1
noncomputable def c617trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xaa69aaf5566ab0005a09b10c0016826c4316abe098aac5aaf8266ab16abe098aac00168266ab0fabe09b10c1aaf8262ab0fabe098aac1aaf8266ab0001a09b10c00068266ab06abe09b10c3eaf826
noncomputable def c617trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733365692454) c617trll c617trlr
noncomputable def c617trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x835403566fc05500d59bf535403566fd5880000b1bc41a0059558055000030386200002c6caa680165566a9b6abd55b106daaf556c41afabd55b1069aaf5562a9afabd559aa6beaf5562a9b6abd559aa68016556
noncomputable def c617trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x21880000b5b83540002d6d5880000b5b86200b566fe0d502d59bf56200b566fd4d50000b5b01540b566fd58855f59bf862157d66fd4d555f59bf862003566fc05555f59bf835557d66fd4d502d59bf
noncomputable def c617trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1479617108415) c617trrl c617trrr
noncomputable def c617tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1831428879702) c617trl c617trr
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732694668501) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x1605ab57d406adaaf7d5e6abc0030000), (unpackWindows 13 3 5 0x62186ab055621882b10c41ad534aa6c1aa535402a80028000), c617t⟩
theorem c617tlll_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tlll.values = true := by
  decide +kernel
theorem c617tllr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tllr.values = true := by
  decide +kernel
theorem c617tll_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1832943024832) c617tlll c617tllr (by decide +kernel) c617tlll_closed c617tllr_closed
theorem c617tlrl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tlrl.values = true := by
  decide +kernel
theorem c617tlrr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tlrr.values = true := by
  decide +kernel
theorem c617tlr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1431569258421) c617tlrl c617tlrr (by decide +kernel) c617tlrl_closed c617tlrr_closed
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1479706319948) c617tll c617tlr (by decide +kernel) c617tll_closed c617tlr_closed
theorem c617trll_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trll.values = true := by
  decide +kernel
theorem c617trlr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trlr.values = true := by
  decide +kernel
theorem c617trl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733365692454) c617trll c617trlr (by decide +kernel) c617trll_closed c617trlr_closed
theorem c617trrl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trrl.values = true := by
  decide +kernel
theorem c617trrr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trrr.values = true := by
  decide +kernel
theorem c617trr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1479617108415) c617trrl c617trrr (by decide +kernel) c617trrl_closed c617trrr_closed
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1831428879702) c617trl c617trr (by decide +kernel) c617trl_closed c617trr_closed
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 2) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732694668501) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 15756933337
noncomputable def c618tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc4cccc003c403f0000c030300ccc0c0cc
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333fcc003303fc300ecccf400fd033f433ce
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 3 3 2 0x3300), c618t⟩
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tl.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 2) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 2) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 15756933397
noncomputable def c619tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf0f400f103fc7303d00fc00c0c000c030300f0c0c0cc
noncomputable def c619tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff3300cc3030cc0c00030c0383c0e0cf38c003
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0ccc00), (unpackWindows 3 3 2 0x3300), c619t⟩
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tl.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tr.values = true := by
  decide +kernel
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 2) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 15756933437
noncomputable def c620tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcffc3303cccfc00ff00ffc3f03000fc33030000c030303c0c033f0
noncomputable def c620tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333fc3cff003fc30ff033fccc3f0f0fcfc0f0c0fc0c3f3f0fc
noncomputable def c620tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61500) c620tll c620tlr
noncomputable def c620trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f4f0fd003f4c0fd0c3f400f103fc4fffc33ff33ffcffff3303d
noncomputable def c620trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffc3fce3000cc0ffcfff4300eccff40ffd33ff433ce
noncomputable def c620tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c620trl c620trr
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c620t⟩
theorem c620tll_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tll.values = true := by
  decide +kernel
theorem c620tlr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tlr.values = true := by
  decide +kernel
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61500) c620tll c620tlr (by decide +kernel) c620tll_closed c620tlr_closed
theorem c620trl_closed : every (GhostNGram.checkLocal c620M c620S 2) c620trl.values = true := by
  decide +kernel
theorem c620trr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620trr.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c620trl c620trr (by decide +kernel) c620trl_closed c620trr_closed
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 2) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 15756933457
noncomputable def c621t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3000cc0ff003f4300e0cf3800f103fc403f0000c03030303f3303d
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c621t⟩
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 2) c621t.values = true := by
  decide +kernel
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 15756933477
noncomputable def c622tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x330c8016ac00154032733330cdaadac0cc32dab6b00aacdaadac02ab2005ab00002b6adaa8000b6ab6aa000036af180000000006000001aaf180000a001aaa0aacb6adac0
noncomputable def c622tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcc26dab5354aa9daad4d5000156d5e54aa980064d52aa6dab535400000032810001578ca0559802c9ccc566156a733219855a9ccc86600b2733000000d5795
noncomputable def c622tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22906838220) c622tll c622tlr
noncomputable def c622trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2ab2001a098aacb6ad826000a00014380029aaf50e000adabd43805502d56e556600b55b9559855b56e5cc26005935405555b56e5866156d5b9619802d56e5
noncomputable def c622trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15556d66fe1980000b5b56600b566de19802d59b7015403566fd5980000b1b566156d66df30c80168262ab36ab609b30cdaad82601540000c0e19855b59b7
noncomputable def c622tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3508106090534) c622trl c622trr
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3507338532053) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xb02d5ab6a0355b579aafb55adab40030000), (unpackWindows 7 3 5 0x19864aacc330566002a80028000), c622t⟩
theorem c622tll_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tll.values = true := by
  decide +kernel
theorem c622tlr_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tlr.values = true := by
  decide +kernel
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22906838220) c622tll c622tlr (by decide +kernel) c622tll_closed c622tlr_closed
theorem c622trl_closed : every (GhostNGram.checkLocal c622M c622S 2) c622trl.values = true := by
  decide +kernel
theorem c622trr_closed : every (GhostNGram.checkLocal c622M c622S 2) c622trr.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3508106090534) c622trl c622trr (by decide +kernel) c622trl_closed c622trr_closed
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 2) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3507338532053) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 15756933537
noncomputable def c623tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc7303d30ff0cffc003c40ff00ffc003f0000c030300cfc0c0fc
noncomputable def c623tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffc3fce3000cc0ffcfff4300ecc3f733fd03ff433ce
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c623t⟩
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tl.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tr.values = true := by
  decide +kernel
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 2) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 15756933597
noncomputable def c624tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0f7333d033c4ccfc003c40ff103cf03f3000fc00330000c030300ccc0c0fc
noncomputable def c624tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303fcccff30f0c0cc33330c33c33000c3f0e0cf38300e003f40cfd0cc38c0c3
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212797) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c624t⟩
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tl.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tr.values = true := by
  decide +kernel
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 2) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212797) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 17036933217
noncomputable def c625tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1a86c1f37a06a1a0041e80002c1f37a02a1b07cde8000280067a00000000060000019eb180000137ac600a8680107a0
noncomputable def c625tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4350083e6d40003e6f5950150083e6d40003d632812a1b37cde81a86cdf37a00000000ca0400000cf595
noncomputable def c625tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 752826272) c625tll c625tlr
noncomputable def c625trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6a1b07cd0f9a86801043e2a1b07cd0f8002cdeb40e4350f9be6d4002800040e000a67ad038a86800643e
noncomputable def c625trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4350f9bdb3d0d400008434350083db3c05400cf6af6a1b37cd0f805400003034350000206c0543e6f6af
noncomputable def c625tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723381072958) c625trl c625trr
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22614047157) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x26f9c1f30020f9bc10780cf9bd667ac0030000), (unpackWindows 6 3 5 0x1a86950d435002a00028000), c625t⟩
theorem c625tll_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tll.values = true := by
  decide +kernel
theorem c625tlr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tlr.values = true := by
  decide +kernel
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 752826272) c625tll c625tlr (by decide +kernel) c625tll_closed c625tlr_closed
theorem c625trl_closed : every (GhostNGram.checkLocal c625M c625S 2) c625trl.values = true := by
  decide +kernel
theorem c625trr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625trr.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723381072958) c625trl c625trr (by decide +kernel) c625trl_closed c625trr_closed
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 2) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22614047157) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 20876933217
noncomputable def c626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fcfce3038ccec00c0fd03c43f10fc003030c0cf03fc03fd
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c626t⟩
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  decide +kernel
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 22156933377
noncomputable def c627tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32810001788ca04002eaf17642e72006afc0b9cde3abf0000a001ae80002de3aba0000000006000001af11800001abc46000005e2cbc8
noncomputable def c627tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800040e000a6bc503805c80cbcf101720d2f3c405cc74bcf1000babd728405c83578e50000035e2540004757895000a6bd728405cc7578e5
noncomputable def c627tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 72970881) c627tll c627tlr
noncomputable def c627trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x339e0000d1b01506bc74cc05cc757e56000b78b117805400003032e7378eb8b805c80d7e56000178ba458b9c8006e2e2e72006b8b805c8357e56
noncomputable def c627trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x339e1af1d6bce79abc75acb9e001a5df2e7978e977f39e0000d6b01500d5eb1c0544757ac700246bc58ec0096af163b0150035eb1cb9e00065df
noncomputable def c627tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22660717875) c627trl c627trr
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 783225870) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f1d001a8eae0d5c06beaf135e378b00030000), (unpackWindows 4 3 5 0x2e7202e40028000), c627t⟩
theorem c627tll_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tll.values = true := by
  decide +kernel
theorem c627tlr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tlr.values = true := by
  decide +kernel
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 72970881) c627tll c627tlr (by decide +kernel) c627tll_closed c627tlr_closed
theorem c627trl_closed : every (GhostNGram.checkLocal c627M c627S 2) c627trl.values = true := by
  decide +kernel
theorem c627trr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627trr.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22660717875) c627trl c627trr (by decide +kernel) c627trl_closed c627trr_closed
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 2) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 783225870) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 22156933577
noncomputable def c628tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x3281017390001abf0067390001abf00000506af17e400000000001800000001af11800000500006ba00001906af17e4
noncomputable def c628tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1906af5cf1000b9000cbcf1003390034bcf1000b9003578e500000000d78950000501af5ca100000d5e2dcc900339003578e5
noncomputable def c628tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 904016513) c628tll c628tlr
noncomputable def c628tr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xce73c00000d6b0173c000065df0673c0001a5df000a8000d7ac72e73c00000d1b0001206af16bf0033c00357ac700000d5e2f966000b9000d7e560033900357e56067390001ae2e0000501af140e00000d5e2f9160173900006e2e0001906af1e36000a800000303
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 21474837518) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0x1a00357000d706af101af10000600000), (unpackWindows 7 4 5 0x67390173900339000b9000190000500000), c628t⟩
theorem c628tll_closed : every (GhostNGram.checkLocal c628M c628S 3) c628tll.values = true := by
  decide +kernel
theorem c628tlr_closed : every (GhostNGram.checkLocal c628M c628S 3) c628tlr.values = true := by
  decide +kernel
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 3) c628tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 904016513) c628tll c628tlr (by decide +kernel) c628tll_closed c628tlr_closed
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 3) c628tr.values = true := by
  decide +kernel
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 3) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 21474837518) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 23437253217
noncomputable def c629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f43f1c0f40fd0fc0ff000c0c3033c00f1
noncomputable def c629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff003c0ff0ff3038ccecff4cc23f08fce
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c629t⟩
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tl.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tr.values = true := by
  decide +kernel
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 23437413217
noncomputable def c630tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x439a716621ce59c59888b967166222829c7770420a71ddc1c829c77704396716621c819c7770005a7165010819c77700050063c800000003000003cb0c0000192c30000567165022819c7770
noncomputable def c630tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x18f2c5400000c5010002c31405ce40ca9d08b9014a7410e40ca9d08b9032a7410e40529d07200326ea22800c9ba88a000c6ea22e69c598842000c6ea1c80031ba84200326ea1ce40529d0
noncomputable def c630tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 124128090504) c630tlll c630tllr
noncomputable def c630tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x150ca9c7960714a71e5e62529c79798b1671e5150c59c7960731671e5150529c7960731df981e62c9be6045431df981150c9be604540c6f98181c31be607988c6f98181cc9be60798b1df981
noncomputable def c630tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x1ce403346e8a0032a9790e403346e8a0014a97908001aa5e720014a979c800caa5e15018f7938014f4d0220056534088014f2c80ee62ca9c79401400080e00564b2038543165e4e
noncomputable def c630tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 139371114981) c630tlrl c630tlrr
noncomputable def c630tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 51792661) c630tll c630tlr
noncomputable def c630trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x720a67724a28199dc92420a67724908199dc9281cc6f81eb98b1be07a720667724b98b25e07ae6251781ea07325e07a15019781e90e40cb46e739032d1ba2e40cb46e81c51781e85431be07a
noncomputable def c630trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x420a7192f9c819c64be8a067192fa2e699e2b2439a678ac9ce699e2b242067192f9ce599e2b2e62ca97a790e599e2b2e625297a7a073165e9ee62c597a7a0714a5e9e81cca97a7a2e599e2b2
noncomputable def c630trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 148220009618) c630trll c630trlr
noncomputable def c630trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x71e671bd9e0a800325341e671bd9f9d000143314818f4cbc52316532f41e0065cfc520000603739a71b37a2e69c6cde8b9671b37a2829c64be439671b379ce59c6cde439a71b37a0a8000c1b
noncomputable def c630trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 15 0x39d00032cbe6cca99f1e0a80032cbe6c5299f1f9b31667c78245299f1e0932a67c789e0325e9e2780517a771e0325e9e27a9c6f6741ea71bd9dc7a9c6f6771e0145e9e0931667c7
noncomputable def c630trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 148069183335) c630trrl c630trrr
noncomputable def c630tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 122450371774) c630trl c630trr
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 149854303342) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 2 6 0x32a71671ca9529c5901418f00c64b3cb006000), (unpackWindows 11 2 6 0x8b9739439e628a072042081c150005000), c630t⟩
theorem c630tlll_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tlll.values = true := by
  decide +kernel
theorem c630tllr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tllr.values = true := by
  decide +kernel
theorem c630tll_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 124128090504) c630tlll c630tllr (by decide +kernel) c630tlll_closed c630tllr_closed
theorem c630tlrl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tlrl.values = true := by
  decide +kernel
theorem c630tlrr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tlrr.values = true := by
  decide +kernel
theorem c630tlr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 139371114981) c630tlrl c630tlrr (by decide +kernel) c630tlrl_closed c630tlrr_closed
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 51792661) c630tll c630tlr (by decide +kernel) c630tll_closed c630tlr_closed
theorem c630trll_closed : every (GhostNGram.checkLocal c630M c630S 1) c630trll.values = true := by
  decide +kernel
theorem c630trlr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630trlr.values = true := by
  decide +kernel
theorem c630trl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 148220009618) c630trll c630trlr (by decide +kernel) c630trll_closed c630trlr_closed
theorem c630trrl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630trrl.values = true := by
  decide +kernel
theorem c630trrr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630trrr.values = true := by
  decide +kernel
theorem c630trr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 148069183335) c630trrl c630trrr (by decide +kernel) c630trrl_closed c630trrr_closed
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 122450371774) c630trl c630trr (by decide +kernel) c630trl_closed c630trr_closed
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 149854303342) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 23437573217
noncomputable def c631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff3f38c0e333b00333083f103f43f000c0c3003c4fc2
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c631t⟩
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  decide +kernel
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 23438053217
noncomputable def c632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc23f083f10cf40fd03c03f000c0c303cc00f1
noncomputable def c632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff3c3c0ff33fc00f3033c38cce3f3b0c3
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c632t⟩
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tl.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tr.values = true := by
  decide +kernel
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 23438213217
noncomputable def c633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303830e03f4cc23f083f003c433000c0c303cc03f1
noncomputable def c633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffcf0f03fccfc0c3c30f0033338fcecc0c3c3
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c633t⟩
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tl.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tr.values = true := by
  decide +kernel
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 23438373217
noncomputable def c634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e0308cc23f080f10fc4f3000c0c300fc00fd
noncomputable def c634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff03f0cff33fcc0f0c33f3b0030c0f3c3
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c634t⟩
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tl.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tr.values = true := by
  decide +kernel
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 23439173217
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e03f4cf23fc80f100c0c300fc03f1
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcffcfffc3f3f3b003c0ff0ff
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 23439653217
noncomputable def c636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fcfce3038ccec00ccf203f43fd03c403030c03f00fc4ff2
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c636t⟩
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  decide +kernel
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 23439813217
noncomputable def c637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff203f4cf20fc80f100c0c300fc03f1
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff00333383ce3f3b03f
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c637t⟩
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tl.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 23439973217
noncomputable def c638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc8c0e03f4cf20fc83f003c433000c0c303cc03f1
noncomputable def c638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0ff33fc3ff0c30f0f0033338fcecc0f3c3
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c638t⟩
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tl.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tr.values = true := by
  decide +kernel
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 24716933257
noncomputable def c639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fccc33f3b0033f0cc0e0fc40fd0c3003030c03f003c4cce
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c639t⟩
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  decide +kernel
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 24716933457
noncomputable def c640tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0f3cfcf03f000c0c30f0c033c
noncomputable def c640tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4ff1ffc7cf1fff00f133c43f1
noncomputable def c640tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c640tll c640tlr
noncomputable def c640trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f38ccef338c0ef3f4ffdfff7c0e
noncomputable def c640trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcfc3c00ccc3f30ffc3
noncomputable def c640tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c640trl c640trr
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c640t⟩
theorem c640tll_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tll.values = true := by
  decide +kernel
theorem c640tlr_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tlr.values = true := by
  decide +kernel
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c640tll c640tlr (by decide +kernel) c640tll_closed c640tlr_closed
theorem c640trl_closed : every (GhostNGram.checkLocal c640M c640S 1) c640trl.values = true := by
  decide +kernel
theorem c640trr_closed : every (GhostNGram.checkLocal c640M c640S 1) c640trr.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c640trl c640trr (by decide +kernel) c640trl_closed c640trr_closed
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 1676941217
noncomputable def c641tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f13cfc7c0f100fc433f1cc0c000f1000c300300c0c0c0f1
noncomputable def c641tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00ff003cf0cefc338c0030c03b300e003f4c0fdf03f430ce
noncomputable def c641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c641tl c641tr
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c641t⟩
theorem c641tl_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tl.values = true := by
  decide +kernel
theorem c641tr_closed : every (GhostNGram.checkLocal c641M c641S 2) c641tr.values = true := by
  decide +kernel
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 2) c641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c641tl c641tr (by decide +kernel) c641tl_closed c641tr_closed
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 2957101217
noncomputable def c642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3f403d03f4ff10fc73f1ffc4cf103c70f1f0c0030c0c0c3000c7cf1
noncomputable def c642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f00fc33ffcef338fcec00fc0e3008c0e3ff7cfd0ff73fdfff4cce
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c642t⟩
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tl.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tr.values = true := by
  decide +kernel
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 2958701217
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f4cfd00f4ff1ffc40fd0fc40f1c3c7c3000c0c3000c73f1
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33f3cfc00cfceff3b00f3338c323038ffd0ff73fdfff7cce
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 4237101217
noncomputable def c644tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c3c4cf1f3c7c3000c303030c00f1
noncomputable def c644tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf3f43fdcff70fd3fc7ff103f4cfd
noncomputable def c644tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c644tll c644tlr
noncomputable def c644trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce333bcce0f3bc0e000800e30380ce
noncomputable def c644trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f00f000f003003c0cf
noncomputable def c644tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c644trl c644trr
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c644t⟩
theorem c644tll_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tll.values = true := by
  decide +kernel
theorem c644tlr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tlr.values = true := by
  decide +kernel
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c644tll c644tlr (by decide +kernel) c644tll_closed c644tlr_closed
theorem c644trl_closed : every (GhostNGram.checkLocal c644M c644S 1) c644trl.values = true := by
  decide +kernel
theorem c644trr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644trr.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c644trl c644trr (by decide +kernel) c644trl_closed c644trr_closed
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 4238381217
noncomputable def c645tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c3c4cf1f3c7c3000c303030c00f1
noncomputable def c645tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf3f43fdcff70fd3fc7ff103f4cfd
noncomputable def c645tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c645tll c645tlr
noncomputable def c645trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce333bcce0f3bc0e000800e30380ce
noncomputable def c645trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f00f000f003003c0cf
noncomputable def c645tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c645trl c645trr
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c645t⟩
theorem c645tll_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tll.values = true := by
  decide +kernel
theorem c645tlr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tlr.values = true := by
  decide +kernel
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c645tll c645tlr (by decide +kernel) c645tll_closed c645tlr_closed
theorem c645trl_closed : every (GhostNGram.checkLocal c645M c645S 1) c645trl.values = true := by
  decide +kernel
theorem c645trr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645trr.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c645trl c645trr (by decide +kernel) c645trl_closed c645trr_closed
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 4238701217
noncomputable def c646tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c3c4cf1f3c7c3000c303030c00f1
noncomputable def c646tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf3f43fdcff70fd3fc7ff103f4cfd
noncomputable def c646tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c646tll c646tlr
noncomputable def c646trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfce333bcce0f3bc0e00c800e30380ce
noncomputable def c646trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f00f000f003003c0cf
noncomputable def c646tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c646trl c646trr
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c646t⟩
theorem c646tll_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tll.values = true := by
  decide +kernel
theorem c646tlr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tlr.values = true := by
  decide +kernel
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c646tll c646tlr (by decide +kernel) c646tll_closed c646tlr_closed
theorem c646trl_closed : every (GhostNGram.checkLocal c646M c646S 1) c646trl.values = true := by
  decide +kernel
theorem c646trr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646trr.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c646trl c646trr (by decide +kernel) c646trl_closed c646trr_closed
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 4239981217
noncomputable def c647tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc73f133c40f1c3c7cf13cc0330ccc0c3000c3030f0c3f30
noncomputable def c647tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf20fc80323ff7ffd0ccbcfd0ff70fdffc40fd33f73fd
noncomputable def c647tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c647tll c647tlr
noncomputable def c647trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c00cfcef3383ceff3bf0e033830e303bc0e3c38cce
noncomputable def c647trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cf0c3f30fc33f3c3003f0c3cc0c0c30f0f00f
noncomputable def c647tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 771) c647trl c647trr
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c647t⟩
theorem c647tll_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tll.values = true := by
  decide +kernel
theorem c647tlr_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tlr.values = true := by
  decide +kernel
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c647tll c647tlr (by decide +kernel) c647tll_closed c647tlr_closed
theorem c647trl_closed : every (GhostNGram.checkLocal c647M c647S 1) c647trl.values = true := by
  decide +kernel
theorem c647trr_closed : every (GhostNGram.checkLocal c647M c647S 1) c647trr.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 771) c647trl c647trr (by decide +kernel) c647trl_closed c647trr_closed
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 10638381217
noncomputable def c648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc03c0033038ccec00c0fd00080f100c0c300fc4c02
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c648t⟩
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  decide +kernel
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 10639981217
noncomputable def c649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3320fc40fd30c8f3000c0c300cc00f1
noncomputable def c649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc30f00fcc3f3033c38ccec00c0c3
noncomputable def c649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c649tl c649tr
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c649t⟩
theorem c649tl_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tl.values = true := by
  decide +kernel
theorem c649tr_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tr.values = true := by
  decide +kernel
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c649tl c649tr (by decide +kernel) c649tl_closed c649tr_closed
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 14476941217
noncomputable def c650tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfd0cfc4f3f1fcfc400f1000c03030cc0c003f1
noncomputable def c650tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00fcc003300fcf0cef03f4300e0c33bf0ce
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c650t⟩
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tl.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 2) c650tr.values = true := by
  decide +kernel
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 2) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 15757101217
noncomputable def c651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3f4c3d03f4ff10fc73f1ffc4cf103c70f1f0c0030c0c0c3030c7cf1
noncomputable def c651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff03fc3fffcef338fcec00fc0ef008c0e3ff7cfd0ff73fdfff4cce
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c651t⟩
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tl.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tr.values = true := by
  decide +kernel
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
