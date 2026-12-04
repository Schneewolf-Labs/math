import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c120M : Machine 4 := unpackMachine4 1031053237
noncomputable def c120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b0330f373cd300b03103c400c00c0cf003330f1
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c120t⟩
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 1) c120t.values = true := by
  decide +kernel
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 1031053257
noncomputable def c121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b0330f373cd30080f1c3c40cc00c0cf0c0c400d
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c121t⟩
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 1) c121t.values = true := by
  decide +kernel
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 1031053277
noncomputable def c122t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ec0ccc020f373cd003b03103c40cc00c0cf000c70f1
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c122t⟩
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 1) c122t.values = true := by
  decide +kernel
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 1031053337
noncomputable def c123tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f1033c400f1c0330c031303c430f0cc3c0c330000c00330f0cc000cc
noncomputable def c123tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f30e300cc330e0c03b300e3cc38c3cdf0f37fcf1cf3c4fcf100f373002
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c123t⟩
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tl.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tr.values = true := by
  decide +kernel
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 2) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 1031053377
noncomputable def c124tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03333f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c124tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0373f13fc7ff103c70f10f333ccc0c43f1
noncomputable def c124tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c124tll c124tlr
noncomputable def c124trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf02fc08c020c0b302ff340020f373cd3f37002
noncomputable def c124trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f3ff38033333bcce3f3b033
noncomputable def c124tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c124trl c124trr
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c124t⟩
theorem c124tll_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tll.values = true := by
  decide +kernel
theorem c124tlr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tlr.values = true := by
  decide +kernel
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c124tll c124tlr (by decide +kernel) c124tll_closed c124tlr_closed
theorem c124trl_closed : every (GhostNGram.checkLocal c124M c124S 1) c124trl.values = true := by
  decide +kernel
theorem c124trr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124trr.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 1) c124tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c124trl c124trr (by decide +kernel) c124trl_closed c124trr_closed
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 1031053397
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c4c031003c40ccc0033300ccc33303cf0033c30cf00c3c00030c00c300f0cc3c33cf0
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc333300cc03330f33830cecc33b3cce0c038c3cdcc008c30d30fc4c00d00f37300e
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 2) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 1031053437
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3031c0f0c3c03f0cf000c0c30f0c003c
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cf34c023038ccdc3c40cdc3343cd
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 1031053457
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c703103c70f1f3c00fc00c303033c30fc
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333008c0ef038fcd30343cdcf37fcd
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 1031053477
noncomputable def c128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0cc3cdcf34c02c0c40f100c0cf003f30f1
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c128t⟩
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  decide +kernel
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 1031053537
noncomputable def c129tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03f0cfc0cf000c00f0c3c3cf0
noncomputable def c129tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c43fc00f00fcc3f33fc
noncomputable def c129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c129tll c129tlr
noncomputable def c129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccfceff38cce3008c0ef338fcd0f373cdc0373f13fc7ff1c337fcd
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c129t⟩
theorem c129tll_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tll.values = true := by
  decide +kernel
theorem c129tlr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tlr.values = true := by
  decide +kernel
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c129tll c129tlr (by decide +kernel) c129tll_closed c129tlr_closed
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tr.values = true := by
  decide +kernel
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 1031053557
noncomputable def c130t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30333038ccecf3700d0f34c020fc40f1c3c40fc00c0cf0c0c73f1
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c130t⟩
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  decide +kernel
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 1031053597
noncomputable def c131tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c40ffcc3ff003fc003f300fcc0ff33ff003fc03ff00cfc000300c3c330f0ccfc3003c
noncomputable def c131tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33fccc3f303fccc0f30ff38c03300fcc300e33f37300230f340ff13033403cd03f3433ce
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c131t⟩
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tl.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 2) c131tr.values = true := by
  decide +kernel
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 2) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 1031061217
noncomputable def c132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ec0cf3cd03343cd30080f1c3c403100c0cf0c0c400d
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c132t⟩
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  decide +kernel
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 1031069217
noncomputable def c133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff100373f1c3c43f13fc7cf0c0c70f000c00f033c00f1
noncomputable def c133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c0cccce033b0cef3380023008fcd0f373cdff34c0e
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c133t⟩
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tl.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tr.values = true := by
  decide +kernel
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 25351077217
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f34c3cd03f34c0cd003c40ff100f373ff003fc03ff00cfc000300c3c330f0ccfc0c031
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3fff03ff03fff00ffc00fc00ff00ffc0ff300fccc3f3300cc300e0cf383fce303cccff3
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 2) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 1031093217
noncomputable def c135tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d26c9a82a9f49b26a0aa7b26c9a87a9e98b26a0002b26c9a87a9ec9b26a1ea78009898000a98b26a0aa2800989800000000600000326c1802a9e0026260aa7a62c9a8
noncomputable def c135tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x14f545937b10155364dec54f501317b10001364d8554f50000a250155164dec40004d83281015404c585405500002812a9e00526a1ea780149a80000000ca040004593615
noncomputable def c135tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2106633669032) c135tll c135tlr
noncomputable def c135trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaa280003027a9e0000c094f5029363d53d5364d8f4055029363d53d40001f44055459363d53d5164d8f4055013163d01540a4dec54f502937b153d404c58f40554d9363d
noncomputable def c135trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1453000048353cc000120caa7801454e2a9f49b1539ea7d26c54e7a9e0051539ea7a62c54e2a9ec9b1539ea78009546000ac9b1438002d26c50e2a9e98b1539ea7b26c54e
noncomputable def c135tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c135trl c135trr
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1440237565873) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0xa02939b27164c098d26c64d898b00048000), (unpackWindows 7 3 5 0xf53caa7a9ea015455140028000), c135t⟩
theorem c135tll_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tll.values = true := by
  decide +kernel
theorem c135tlr_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tlr.values = true := by
  decide +kernel
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2106633669032) c135tll c135tlr (by decide +kernel) c135tll_closed c135tlr_closed
theorem c135trl_closed : every (GhostNGram.checkLocal c135M c135S 2) c135trl.values = true := by
  decide +kernel
theorem c135trr_closed : every (GhostNGram.checkLocal c135M c135S 2) c135trr.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c135trl c135trr (by decide +kernel) c135trl_closed c135trr_closed
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 2) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1440237565873) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 1031109217
noncomputable def c136tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ff0c0c40f10fc33f000c0cf0f3c0ff0
noncomputable def c136tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd0f373cd3f3700dcfc4ff1ffc70cd
noncomputable def c136tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c136tll c136tlr
noncomputable def c136trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e303830ecc38f02f008302cc0bf02
noncomputable def c136trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f303cf0f30fcffce333bcce3f3b033
noncomputable def c136tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c136trl c136trr
noncomputable def c136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c136tl c136tr
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c136t⟩
theorem c136tll_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tll.values = true := by
  decide +kernel
theorem c136tlr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tlr.values = true := by
  decide +kernel
theorem c136tl_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c136tll c136tlr (by decide +kernel) c136tll_closed c136tlr_closed
theorem c136trl_closed : every (GhostNGram.checkLocal c136M c136S 1) c136trl.values = true := by
  decide +kernel
theorem c136trr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136trr.values = true := by
  decide +kernel
theorem c136tr_closed : every (GhostNGram.checkLocal c136M c136S 1) c136tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c136trl c136trr (by decide +kernel) c136trl_closed c136trr_closed
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c136tl c136tr (by decide +kernel) c136tl_closed c136tr_closed
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 1031117237
noncomputable def c137tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8039983c04200e660f01085e5983c842095660f00085e5983c842179660f210d0009aa8002095660f0ac28009b98000000006000005e598147b0a0026e60108255983c
noncomputable def c137tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1580000a060f6000028104200073592108001cd6484340002bc000826f2d6404209bcb590108012ad64043404deb2210d0137ac8842004ab59210826f2d64
noncomputable def c137tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2269893990460) c137tll c137tlr
noncomputable def c137trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xac280003027b0a0000c0810826f57e9842004d5fa400826f57e984209bd5fa410800157e984200055fa60f60000e25015804de4560f6013791583d8002557410801357e9
noncomputable def c137trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x41e00732ce107801ccb3000a9bcb2cc107a6f2cb3841e9bcb2cd8530000483041e04ab2cc1078137656841e000195a1078009656841e04dd95a107812acb3
noncomputable def c137tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090190) c137trl c137trr
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xe01374de404a80048000), (unpackWindows 11 3 5 0x108401080010841e083e0f600ac7b0a56140028000), c137t⟩
theorem c137tll_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tll.values = true := by
  decide +kernel
theorem c137tlr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tlr.values = true := by
  decide +kernel
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2269893990460) c137tll c137tlr (by decide +kernel) c137tll_closed c137tlr_closed
theorem c137trl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trl.values = true := by
  decide +kernel
theorem c137trr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trr.values = true := by
  decide +kernel
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090190) c137trl c137trr (by decide +kernel) c137trl_closed c137trr_closed
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 2) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 1031117257
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5542d6b3501556b5acd405501338150000000ca0400059a32810155385acd40005ad57142a8a00266600005acd1800000000060000042cd18000013855c500550000281
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x13859aec0005ad66bb000a99c2aac002c2d6aab000b6b5aaac002c2cd50e000b6b35438aa28000302001d0b5ad540075ad6b55000a00014394530000483
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1919355733) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5ad685ad3858099a670b59b0b340048000), (unpackWindows 4 3 5 0x15455140028000), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 2) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 2) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1919355733) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 1031117377
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1553856cd405556d5b350000000ca0400055b3281015404ce05400042ad99800016ab666000056d5714000000006000004e157142a8a00266600550000281
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x34e156bb000d5b55aec002a670aab000b0adaaac002dab6aab000b0ab5538002daad54e00010ab8c080005aae302000a00014394530000483
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730815529730) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2d5b42b6adab3854099a670b55b0ab40048000), (unpackWindows 4 3 5 0x15455140028000), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 2) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730815529730) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 1031117397
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55013171501540000a0400000032810000c48ca040003293614000000006000004d891800001174d850aa28009898
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2cd949ab0000e9b120c000526c483000a98ba6ac002cd8950e015549b2894aa28000302000a00014394530000483
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22878276133) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x26ca32938ba604c5317526c74d936240048000), (unpackWindows 4 3 5 0x15455140028000), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 2) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22878276133) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 1031117477
noncomputable def c141tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xdd56176bcd375585daf34fd56176b4d375585dad00fd56176b40001585daf1fa98009a980001585dad0aa28009a980000000060000056177946ea60026a600dd56176b4
noncomputable def c141tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xd37404d67040fd01359c1015404d60575350000c25037404d67074fd03177cc01540000a074dd03177ccd3f5585daf00dd03177cc03f40c5df300000003281
noncomputable def c141tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68004443836) c141tll c141tlr
noncomputable def c141trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1fa6a6b0d5e001e9ac3578006a6b0d5e6ea60025559fa980095566e9a9ac3578aa280003027ea60000c0b4fd013584dd37404d61340fd013584dd3f40002784002800050e
noncomputable def c141trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6e9e9ac2fadfa7a6b0beb6e9a9ac2fadfa6a6b0beb001e9ac2fadba98018bab7ea60062eaf53300004837e9e00635794530000483000a9ac2eac006a6b0beb
noncomputable def c141tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1900388912478) c141trl c141trr
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59325503565) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x18026a9ac00048000), (unpackWindows 16 3 5 0xd3f407eb4dd01ba7ea6dd4dfa7b74f001efd35ba6800d015455140028000), c141t⟩
theorem c141tll_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tll.values = true := by
  decide +kernel
theorem c141tlr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tlr.values = true := by
  decide +kernel
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68004443836) c141tll c141tlr (by decide +kernel) c141tll_closed c141tlr_closed
theorem c141trl_closed : every (GhostNGram.checkLocal c141M c141S 2) c141trl.values = true := by
  decide +kernel
theorem c141trr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141trr.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1900388912478) c141trl c141trr (by decide +kernel) c141trl_closed c141trr_closed
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 2) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59325503565) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 1031117537
noncomputable def c142tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15404ce05405500002810000000ca0400055e328100015655e500004e157940000000060000032af18000010abc600aa28009998
noncomputable def c142tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2a670aab514c000120c002b2acaab000b0ab2aac002b2af50e015538558f4aa28000302000a0001438002c2af50e
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22906754621) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x270ad595026699c2157b2af8558cab00048000), (unpackWindows 4 3 5 0x15455140028000), c142t⟩
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tl.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tr.values = true := by
  decide +kernel
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 2) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22906754621) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 1031117557
noncomputable def c143tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15899c2d540564e16b5500010abca040005aaf281015404ce054aa2800999801540000a0400042d5794000000006000004e1579400016b55e500000003281
noncomputable def c143tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2c2d6ab3000b6b5aacd4530000483000a99c2aac002ce16ab3000b38558f8002c2d563e01596b5ad54aa28000302000a0001438002dad563e
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23155534677) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2d6b42d69c2d6b5616ace15026699c00048000), (unpackWindows 4 3 5 0x15455140028000), c143t⟩
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tl.values = true := by
  decide +kernel
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tr.values = true := by
  decide +kernel
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 2) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23155534677) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 1031117597
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55013171501540000a0400000032810000d48ca040003693694000000006000004da91800001174da50aa28009898
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2cdb49ab0000e9b520c000526d483000a98ba6ac002cda950e015549b6894aa28000302000a00014394530000483
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22878280229) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x26da36938ba604c5317526d74db36a40048000), (unpackWindows 4 3 5 0x15455140028000), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 2) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22878280229) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 1031133237
noncomputable def c145t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303b0330ff73fd300b03103c700c00c0cf033330f1
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c145t⟩
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 1) c145t.values = true := by
  decide +kernel
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 1031133257
noncomputable def c146t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc0230383fd03f70fdcff70f1c0c40f1303003030c0cf0333303d
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c146t⟩
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 1) c146t.values = true := by
  decide +kernel
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 1031133277
noncomputable def c147t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ec0ccc020ff73fdc03b03103c4ccc00c0cf000c70f1
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c147t⟩
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 1) c147t.values = true := by
  decide +kernel
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 1031133337
noncomputable def c148tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xac4aa6ab540158f02553cc00158f54d53cc0000ac0012ab540000502556db0000000000018000000559561800158500009c980000554d56db0
noncomputable def c148tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xac00000281000150255656c0001554d5656c0159502553564000004aacab54000009aacab5401595000095640159554d53564
noncomputable def c148tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 741328989012) c148tll c148tlr
noncomputable def c148trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xac9aaca7d9000ac9aa79abd000ac4aaca7d9000009aadba9500000b2ac3281000ac00139a95000004aadba95000ac4aa79abd
noncomputable def c148trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x2b1f09aa6a9db2b1f00012a9db2b1f04aa6a9db0158f54d5682a000050000060e000055595660e0158f0255682a2b0a600000483
noncomputable def c148tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23660974834434) c148trl c148trr
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 12929) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 5 0x5595654d560255654d53025539aaca4aaca9aa6a4aa6a0012a0000900000), (unpackWindows 5 4 5 0x158f000ac015850000500000), c148t⟩
theorem c148tll_closed : every (GhostNGram.checkLocal c148M c148S 3) c148tll.values = true := by
  decide +kernel
theorem c148tlr_closed : every (GhostNGram.checkLocal c148M c148S 3) c148tlr.values = true := by
  decide +kernel
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 3) c148tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 741328989012) c148tll c148tlr (by decide +kernel) c148tll_closed c148tlr_closed
theorem c148trl_closed : every (GhostNGram.checkLocal c148M c148S 3) c148trl.values = true := by
  decide +kernel
theorem c148trr_closed : every (GhostNGram.checkLocal c148M c148S 3) c148trr.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 3) c148tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23660974834434) c148trl c148trr (by decide +kernel) c148trl_closed c148trr_closed
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 3) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 12929) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 1031133357
noncomputable def c149t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ec0cf3fdccf43fd30080f1c3c4ccc00c0cf0c0c433d
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c149t⟩
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 1) c149t.values = true := by
  decide +kernel
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 1031133377
noncomputable def c150t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330ec0ccc0ecff4c020c380f1c3c4ccc00c0cf0c0c43fd
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c150t⟩
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 1) c150t.values = true := by
  decide +kernel
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 1031133437
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcc0c7cf000c3c3033c3c3c
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033fff4c02303b3fd33f7cfd0ff4ffd
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 1) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 1) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 1031133457
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c7cfcc0c7c31f3c3c3c00c3c3033c0cfc
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccc02f008c0ecff4ffd33f7cfd0ff7ffd
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 1) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 1) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 1031133477
noncomputable def c153t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc0ef03bffdcff4ffd300b0f1c0c40f133f003033c3cf0f3f03fd
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c153t⟩
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 1) c153t.values = true := by
  decide +kernel
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 1031133537
noncomputable def c154tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ccfc0ff0ffc3cf000c0c3033c03f0
noncomputable def c154tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffcc0c43fcc3f0cfcf3f33fc
noncomputable def c154tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c154tll c154tlr
noncomputable def c154trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff7ff10fc73f13fc703d
noncomputable def c154trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccfceff38ccefff4c02303bcce
noncomputable def c154tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c154trl c154trr
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c154t⟩
theorem c154tll_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tll.values = true := by
  decide +kernel
theorem c154tlr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tlr.values = true := by
  decide +kernel
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c154tll c154tlr (by decide +kernel) c154tll_closed c154tlr_closed
theorem c154trl_closed : every (GhostNGram.checkLocal c154M c154S 1) c154trl.values = true := by
  decide +kernel
theorem c154trr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154trr.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 1) c154tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c154trl c154trr (by decide +kernel) c154trl_closed c154trr_closed
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 1) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 1031133557
noncomputable def c155t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0cc3fdcff4c02c0c40f100c0cf033f30f1
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c155t⟩
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 1) c155t.values = true := by
  decide +kernel
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 1031133577
noncomputable def c156tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f1c3c403d30f0cfc00c0c3033c3031
noncomputable def c156tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033c3383cecf38c0e0ff73fd30080ce
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c156t⟩
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tl.values = true := by
  decide +kernel
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 1) c156tr.values = true := by
  decide +kernel
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 1) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
noncomputable def c157M : Machine 4 := unpackMachine4 1031141217
noncomputable def c157tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c70f1f0f703100c0cf0f3c3c31
noncomputable def c157tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cfc02303bffd0ff73fd3ff4c02
noncomputable def c157t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c157tl c157tr
noncomputable def c157S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c157t⟩
theorem c157tl_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tl.values = true := by
  decide +kernel
theorem c157tr_closed : every (GhostNGram.checkLocal c157M c157S 1) c157tr.values = true := by
  decide +kernel
theorem c157t_closed : every (GhostNGram.checkLocal c157M c157S 1) c157t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c157tl c157tr (by decide +kernel) c157tl_closed c157tr_closed
noncomputable def c157 : VerifiedNonhalting4 := ⟨c157M,
  GhostNGram.check_neverHalts c157M c157S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c157t_closed)⟩
noncomputable def c158M : Machine 4 := unpackMachine4 1031149217
noncomputable def c158t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333b033cff4c02303b0f1c0f703100c0cf003c43fd
noncomputable def c158S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c158t⟩
theorem c158t_closed : every (GhostNGram.checkLocal c158M c158S 1) c158t.values = true := by
  decide +kernel
noncomputable def c158 : VerifiedNonhalting4 := ⟨c158M,
  GhostNGram.check_neverHalts c158M c158S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c158t_closed)⟩
noncomputable def c159M : Machine 4 := unpackMachine4 4871157217
noncomputable def c159t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033333f00ecff4c0230380f1c3c403100c0cf0c0c43fd
noncomputable def c159S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c159t⟩
theorem c159t_closed : every (GhostNGram.checkLocal c159M c159S 1) c159t.values = true := by
  decide +kernel
noncomputable def c159 : VerifiedNonhalting4 := ⟨c159M,
  GhostNGram.check_neverHalts c159M c159S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c159t_closed)⟩
noncomputable def c160M : Machine 4 := unpackMachine4 11271157217
noncomputable def c160t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033333c30e3008c0ecc3b0f10ff703100c0cf003c73fd
noncomputable def c160S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c160t⟩
theorem c160t_closed : every (GhostNGram.checkLocal c160M c160S 1) c160t.values = true := by
  decide +kernel
noncomputable def c160 : VerifiedNonhalting4 := ⟨c160M,
  GhostNGram.check_neverHalts c160M c160S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c160t_closed)⟩
noncomputable def c161M : Machine 4 := unpackMachine4 17671157217
noncomputable def c161t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ff03333fcc0efff4c02f03b3fdc3c43fdc0c403033c3cf003c4ffd
noncomputable def c161S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c161t⟩
theorem c161t_closed : every (GhostNGram.checkLocal c161M c161S 1) c161t.values = true := by
  decide +kernel
noncomputable def c161 : VerifiedNonhalting4 := ⟨c161M,
  GhostNGram.check_neverHalts c161M c161S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c161t_closed)⟩
noncomputable def c162M : Machine 4 := unpackMachine4 22791157217
noncomputable def c162t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303333ff3fd3008c0e03c70f100c0cf0c0c43fd
noncomputable def c162S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c162t⟩
theorem c162t_closed : every (GhostNGram.checkLocal c162M c162S 1) c162t.values = true := by
  decide +kernel
noncomputable def c162 : VerifiedNonhalting4 := ⟨c162M,
  GhostNGram.check_neverHalts c162M c162S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c162t_closed)⟩
noncomputable def c163M : Machine 4 := unpackMachine4 1031173217
noncomputable def c163tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c43ff0cffc0c0310cfc333f0000c030f0cc3c00ff0
noncomputable def c163tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300cc300e0cf383fce03ff4cffd303f403fd30ff73002
noncomputable def c163t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c163tl c163tr
noncomputable def c163S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c163t⟩
theorem c163tl_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tl.values = true := by
  decide +kernel
theorem c163tr_closed : every (GhostNGram.checkLocal c163M c163S 2) c163tr.values = true := by
  decide +kernel
theorem c163t_closed : every (GhostNGram.checkLocal c163M c163S 2) c163t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c163tl c163tr (by decide +kernel) c163tl_closed c163tr_closed
noncomputable def c163 : VerifiedNonhalting4 := ⟨c163M,
  GhostNGram.check_neverHalts c163M c163S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c163t_closed)⟩
noncomputable def c164M : Machine 4 := unpackMachine4 1031181217
noncomputable def c164tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff1c0f73f1f3c43f13fc40f1c3c7cf000c0cf0c0c4cf1
noncomputable def c164tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff3b033333bcce3f38c023038ffd0ff73fdfff7c0e
noncomputable def c164t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c164tl c164tr
noncomputable def c164S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c164t⟩
theorem c164tl_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tl.values = true := by
  decide +kernel
theorem c164tr_closed : every (GhostNGram.checkLocal c164M c164S 1) c164tr.values = true := by
  decide +kernel
theorem c164t_closed : every (GhostNGram.checkLocal c164M c164S 1) c164t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c164tl c164tr (by decide +kernel) c164tl_closed c164tr_closed
noncomputable def c164 : VerifiedNonhalting4 := ⟨c164M,
  GhostNGram.check_neverHalts c164M c164S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c164t_closed)⟩
noncomputable def c165M : Machine 4 := unpackMachine4 1031197237
noncomputable def c165tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ccc0f3000cccffc0000cc03330ff033fc330f0000c030f003fc03ff0
noncomputable def c165tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ff1cffc70ff1c03c40ff133fc73fcc300c4cfcc03f330fcc0ff3000f1
noncomputable def c165tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c165tll c165tlr
noncomputable def c165trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ceccf3b300233ff7cffd0c03bc3fd03ff703fdf03f403fd30ff70ffd
noncomputable def c165trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff33ffcccff303fcf0ff30ffcc33f3ccfccffce0ff3b3fce300ccf3f3
noncomputable def c165tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c165trl c165trr
noncomputable def c165t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c165tl c165tr
noncomputable def c165S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c165t⟩
theorem c165tll_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tll.values = true := by
  decide +kernel
theorem c165tlr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tlr.values = true := by
  decide +kernel
theorem c165tl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c165tll c165tlr (by decide +kernel) c165tll_closed c165tlr_closed
theorem c165trl_closed : every (GhostNGram.checkLocal c165M c165S 2) c165trl.values = true := by
  decide +kernel
theorem c165trr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165trr.values = true := by
  decide +kernel
theorem c165tr_closed : every (GhostNGram.checkLocal c165M c165S 2) c165tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c165trl c165trr (by decide +kernel) c165trl_closed c165trr_closed
theorem c165t_closed : every (GhostNGram.checkLocal c165M c165S 2) c165t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c165tl c165tr (by decide +kernel) c165tl_closed c165tr_closed
noncomputable def c165 : VerifiedNonhalting4 := ⟨c165M,
  GhostNGram.check_neverHalts c165M c165S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c165t_closed)⟩
noncomputable def c166M : Machine 4 := unpackMachine4 1031197257
noncomputable def c166tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff703fd03fc4c031003c4c0fd03f303ff0cffc330f0000c030f003fc0cfcc
noncomputable def c166tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffcf3ff303fcc33f3ccfcccff30ff38300e0cf38cffd03ff70ffdcc008c033
noncomputable def c166t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c166tl c166tr
noncomputable def c166S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c166t⟩
theorem c166tl_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tl.values = true := by
  decide +kernel
theorem c166tr_closed : every (GhostNGram.checkLocal c166M c166S 2) c166tr.values = true := by
  decide +kernel
theorem c166t_closed : every (GhostNGram.checkLocal c166M c166S 2) c166t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c166tl c166tr (by decide +kernel) c166tl_closed c166tr_closed
noncomputable def c166 : VerifiedNonhalting4 := ⟨c166M,
  GhostNGram.check_neverHalts c166M c166S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c166t_closed)⟩
noncomputable def c167M : Machine 4 := unpackMachine4 1031197277
noncomputable def c167tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf1cff30c03133f300fccc3f303fcc0ffc30ff033fc330f0000c030f003fc33ff0
noncomputable def c167tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0ff40ffdc0ff7c0fd00ff4c3fdc03f73ff1003f4cff103fc70ff10ffc4c0fd
noncomputable def c167tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c167tll c167tlr
noncomputable def c167trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f383fce03f3b33ce3cf3b0fce30f3803cec0f3b300233ff7cffd0c03833ce
noncomputable def c167trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffccfff333fcc0ff3c3fcc3ff3ccfccc3f30cfcc03f33ff38c033c0fccf3f3
noncomputable def c167tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c167trl c167trr
noncomputable def c167t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200701) c167tl c167tr
noncomputable def c167S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c167t⟩
theorem c167tll_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tll.values = true := by
  decide +kernel
theorem c167tlr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tlr.values = true := by
  decide +kernel
theorem c167tl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c167tll c167tlr (by decide +kernel) c167tll_closed c167tlr_closed
theorem c167trl_closed : every (GhostNGram.checkLocal c167M c167S 2) c167trl.values = true := by
  decide +kernel
theorem c167trr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167trr.values = true := by
  decide +kernel
theorem c167tr_closed : every (GhostNGram.checkLocal c167M c167S 2) c167tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c167trl c167trr (by decide +kernel) c167trl_closed c167trr_closed
theorem c167t_closed : every (GhostNGram.checkLocal c167M c167S 2) c167t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200701) c167tl c167tr (by decide +kernel) c167tl_closed c167tr_closed
noncomputable def c167 : VerifiedNonhalting4 := ⟨c167M,
  GhostNGram.check_neverHalts c167M c167S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c167t_closed)⟩
noncomputable def c168M : Machine 4 := unpackMachine4 1031197337
noncomputable def c168tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcc33f300ff000f30c3cccfcc030f0000c00f300fcc330f0
noncomputable def c168tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333f4cf3d303f40cfd03fc4cff1003c40cf130fc4c03d
noncomputable def c168tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c168tll c168tlr
noncomputable def c168trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcecff3b3cce0cf3b33ce0c0383f0e30ff4cffdcc00b30ce
noncomputable def c168trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffcf33f303fcc3ff3cf3cc03f30c3cf30f30f3cc33f3
noncomputable def c168tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c168trl c168trr
noncomputable def c168t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c168tl c168tr
noncomputable def c168S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c168t⟩
theorem c168tll_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tll.values = true := by
  decide +kernel
theorem c168tlr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tlr.values = true := by
  decide +kernel
theorem c168tl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c168tll c168tlr (by decide +kernel) c168tll_closed c168tlr_closed
theorem c168trl_closed : every (GhostNGram.checkLocal c168M c168S 2) c168trl.values = true := by
  decide +kernel
theorem c168trr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168trr.values = true := by
  decide +kernel
theorem c168tr_closed : every (GhostNGram.checkLocal c168M c168S 2) c168tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c168trl c168trr (by decide +kernel) c168trl_closed c168trr_closed
theorem c168t_closed : every (GhostNGram.checkLocal c168M c168S 2) c168t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c168tl c168tr (by decide +kernel) c168tl_closed c168tr_closed
noncomputable def c168 : VerifiedNonhalting4 := ⟨c168M,
  GhostNGram.check_neverHalts c168M c168S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c168t_closed)⟩
noncomputable def c169M : Machine 4 := unpackMachine4 1031197377
noncomputable def c169tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ff4c3fd03ff4c0fd003c40ff100ff4cfcccffc00fcc03fc000300c3c330f00ffc0c031
noncomputable def c169tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff333fcc3ff3ccfccc3f30cfcc0ff3300cc33ce0ff3b3f0203c083f020c03803f3
noncomputable def c169t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c169tl c169tr
noncomputable def c169S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c169t⟩
theorem c169tl_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tl.values = true := by
  decide +kernel
theorem c169tr_closed : every (GhostNGram.checkLocal c169M c169S 2) c169tr.values = true := by
  decide +kernel
theorem c169t_closed : every (GhostNGram.checkLocal c169M c169S 2) c169t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c169tl c169tr (by decide +kernel) c169tl_closed c169tr_closed
noncomputable def c169 : VerifiedNonhalting4 := ⟨c169M,
  GhostNGram.check_neverHalts c169M c169S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c169t_closed)⟩
noncomputable def c170M : Machine 4 := unpackMachine4 1031197397
noncomputable def c170tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcc33f30cccc00f30c3cc033c00ff0000c030f0cc3c00ccc
noncomputable def c170tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff4c0fd333f403fd300f4c33d003c403f103fc4cf3d
noncomputable def c170tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c170tll c170tlr
noncomputable def c170trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333303cccc03300ccc33330f33833cecc008300e0c3383fce
noncomputable def c170trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffcf33f303fcc3ff30f3cf3cf3cfccc30f3cc3cc33f3
noncomputable def c170tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16179) c170trl c170trr
noncomputable def c170t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c170tl c170tr
noncomputable def c170S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c170t⟩
theorem c170tll_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tll.values = true := by
  decide +kernel
theorem c170tlr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tlr.values = true := by
  decide +kernel
theorem c170tl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c170tll c170tlr (by decide +kernel) c170tll_closed c170tlr_closed
theorem c170trl_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trl.values = true := by
  decide +kernel
theorem c170trr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170trr.values = true := by
  decide +kernel
theorem c170tr_closed : every (GhostNGram.checkLocal c170M c170S 2) c170tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16179) c170trl c170trr (by decide +kernel) c170trl_closed c170trr_closed
theorem c170t_closed : every (GhostNGram.checkLocal c170M c170S 2) c170t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c170tl c170tr (by decide +kernel) c170tl_closed c170tr_closed
noncomputable def c170 : VerifiedNonhalting4 := ⟨c170M,
  GhostNGram.check_neverHalts c170M c170S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c170t_closed)⟩
noncomputable def c171M : Machine 4 := unpackMachine4 1031197477
noncomputable def c171tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff4c3fd003c40ff1303f40ffc33ff330f0000c030f003fc0c031
noncomputable def c171tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcf3ff30cfcf33f303fcc3fcecff3833cecc008300eccf38c033
noncomputable def c171t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c171tl c171tr
noncomputable def c171S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c171t⟩
theorem c171tl_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tl.values = true := by
  decide +kernel
theorem c171tr_closed : every (GhostNGram.checkLocal c171M c171S 2) c171tr.values = true := by
  decide +kernel
theorem c171t_closed : every (GhostNGram.checkLocal c171M c171S 2) c171t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c171tl c171tr (by decide +kernel) c171tl_closed c171tr_closed
noncomputable def c171 : VerifiedNonhalting4 := ⟨c171M,
  GhostNGram.check_neverHalts c171M c171S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c171t_closed)⟩
noncomputable def c172M : Machine 4 := unpackMachine4 1031197537
noncomputable def c172tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fd00ff400f133ff0c03103fc43ff0cffc330f0000c030f003fc00ffc
noncomputable def c172tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcf3ff30cfcf33f303fcc33ce0ff3b300203ff4cffd0c038c033
noncomputable def c172t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c172tl c172tr
noncomputable def c172S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c172t⟩
theorem c172tl_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tl.values = true := by
  decide +kernel
theorem c172tr_closed : every (GhostNGram.checkLocal c172M c172S 2) c172tr.values = true := by
  decide +kernel
theorem c172t_closed : every (GhostNGram.checkLocal c172M c172S 2) c172t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c172tl c172tr (by decide +kernel) c172tl_closed c172tr_closed
noncomputable def c172 : VerifiedNonhalting4 := ⟨c172M,
  GhostNGram.check_neverHalts c172M c172S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c172t_closed)⟩
noncomputable def c173M : Machine 4 := unpackMachine4 1031197557
noncomputable def c173tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfff0cffc0fff00ff0000c030f0cc3c00ffc
noncomputable def c173tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff7c0fd00ff73ff1003c40ff10ffc4c0fd
noncomputable def c173tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c173tll c173tlr
noncomputable def c173trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3833ce3cf3b300203ff4cffdf3ff4300e
noncomputable def c173trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffcc3ff3cffccf3f3300cc33f3ccfcc0ff3
noncomputable def c173tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c173trl c173trr
noncomputable def c173t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c173tl c173tr
noncomputable def c173S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0xfcc3300), c173t⟩
theorem c173tll_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tll.values = true := by
  decide +kernel
theorem c173tlr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tlr.values = true := by
  decide +kernel
theorem c173tl_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c173tll c173tlr (by decide +kernel) c173tll_closed c173tlr_closed
theorem c173trl_closed : every (GhostNGram.checkLocal c173M c173S 2) c173trl.values = true := by
  decide +kernel
theorem c173trr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173trr.values = true := by
  decide +kernel
theorem c173tr_closed : every (GhostNGram.checkLocal c173M c173S 2) c173tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c173trl c173trr (by decide +kernel) c173trl_closed c173trr_closed
theorem c173t_closed : every (GhostNGram.checkLocal c173M c173S 2) c173t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c173tl c173tr (by decide +kernel) c173tl_closed c173tr_closed
noncomputable def c173 : VerifiedNonhalting4 := ⟨c173M,
  GhostNGram.check_neverHalts c173M c173S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c173t_closed)⟩
noncomputable def c174M : Machine 4 := unpackMachine4 1031197597
noncomputable def c174tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd00ff4c031003c40ff103fc00ffc000c030f0cc3c0cffc
noncomputable def c174tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3cffcc33f3ccfcc0ff30cf383fce33ff730020c038c033
noncomputable def c174t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c174tl c174tr
noncomputable def c174S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c174t⟩
theorem c174tl_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tl.values = true := by
  decide +kernel
theorem c174tr_closed : every (GhostNGram.checkLocal c174M c174S 2) c174tr.values = true := by
  decide +kernel
theorem c174t_closed : every (GhostNGram.checkLocal c174M c174S 2) c174t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c174tl c174tr (by decide +kernel) c174tl_closed c174tr_closed
noncomputable def c174 : VerifiedNonhalting4 := ⟨c174M,
  GhostNGram.check_neverHalts c174M c174S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c174t_closed)⟩
noncomputable def c175M : Machine 4 := unpackMachine4 8839093217
noncomputable def c175tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c400cd003c4c0f1033c43330cccc33030000c0303000cc0c031
noncomputable def c175tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0333003f300e0cc3b330e0c30b30c203334cccdcc008300e
noncomputable def c175t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c175tl c175tr
noncomputable def c175S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c175t⟩
theorem c175tl_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tl.values = true := by
  decide +kernel
theorem c175tr_closed : every (GhostNGram.checkLocal c175M c175S 2) c175tr.values = true := by
  decide +kernel
theorem c175t_closed : every (GhostNGram.checkLocal c175M c175S 2) c175t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c175tl c175tr (by decide +kernel) c175tl_closed c175tr_closed
noncomputable def c175 : VerifiedNonhalting4 := ⟨c175M,
  GhostNGram.check_neverHalts c175M c175S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c175t_closed)⟩
noncomputable def c176M : Machine 4 := unpackMachine4 8839117217
noncomputable def c176tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cc400f1cccc0c031330c43c30cf0c33030000c03030030c03330
noncomputable def c176tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3080cc2ccc0800c20c308cccdcc008c0cdc0c3400cd033373c02
noncomputable def c176tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c176tll c176tlr
noncomputable def c176trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc333300cc0c33330cc3c0e0333b33c2cf30833c20c038ccce
noncomputable def c176trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cf3333ccc0f00c3cc30f0003cc00fcccccc0f3333cc0c0f
noncomputable def c176tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13107) c176trl c176trr
noncomputable def c176t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c176tl c176tr
noncomputable def c176S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c176t⟩
theorem c176tll_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tll.values = true := by
  decide +kernel
theorem c176tlr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tlr.values = true := by
  decide +kernel
theorem c176tl_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c176tll c176tlr (by decide +kernel) c176tll_closed c176tlr_closed
theorem c176trl_closed : every (GhostNGram.checkLocal c176M c176S 2) c176trl.values = true := by
  decide +kernel
theorem c176trr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176trr.values = true := by
  decide +kernel
theorem c176tr_closed : every (GhostNGram.checkLocal c176M c176S 2) c176tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13107) c176trl c176trr (by decide +kernel) c176trl_closed c176trr_closed
theorem c176t_closed : every (GhostNGram.checkLocal c176M c176S 2) c176t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c176tl c176tr (by decide +kernel) c176tl_closed c176tr_closed
noncomputable def c176 : VerifiedNonhalting4 := ⟨c176M,
  GhostNGram.check_neverHalts c176M c176S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c176t_closed)⟩
noncomputable def c177M : Machine 4 := unpackMachine4 8839173217
noncomputable def c177tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c40ff10ffc33ff0300c433f0ccfc33030000c0303000fc00ff0
noncomputable def c177tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300ccc00f0c03833ce0ff3b30020c3080ffd303f4c3fd33ff730c2
noncomputable def c177t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c177tl c177tr
noncomputable def c177S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c177t⟩
theorem c177tl_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tl.values = true := by
  decide +kernel
theorem c177tr_closed : every (GhostNGram.checkLocal c177M c177S 2) c177tr.values = true := by
  decide +kernel
theorem c177t_closed : every (GhostNGram.checkLocal c177M c177S 2) c177t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c177tl c177tr (by decide +kernel) c177tl_closed c177tr_closed
noncomputable def c177 : VerifiedNonhalting4 := ⟨c177M,
  GhostNGram.check_neverHalts c177M c177S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c177t_closed)⟩
noncomputable def c178M : Machine 4 := unpackMachine4 8839197217
noncomputable def c178tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cf400fd33fc40cf130fc4c03d300c43f30cfcc33030000c0303003cc000f1
noncomputable def c178tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3080fc2cc00b0ffd33ff430c230ff403fdc0ff70cfd303f40cfd333f40ffd
noncomputable def c178tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c178tll c178tlr
noncomputable def c178trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3cf30f3cff380fce33f38c03330f3b3cce00f383f0ecff08300ecc33b33ce
noncomputable def c178trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3ccfcf00f3f3ff33003cc3cf33fcf33f303fccc3f3cf3cc03f30cfcc3ff3
noncomputable def c178tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15603) c178trl c178trr
noncomputable def c178t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16322) c178tl c178tr
noncomputable def c178S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c178t⟩
theorem c178tll_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tll.values = true := by
  decide +kernel
theorem c178tlr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tlr.values = true := by
  decide +kernel
theorem c178tl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c178tll c178tlr (by decide +kernel) c178tll_closed c178tlr_closed
theorem c178trl_closed : every (GhostNGram.checkLocal c178M c178S 2) c178trl.values = true := by
  decide +kernel
theorem c178trr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178trr.values = true := by
  decide +kernel
theorem c178tr_closed : every (GhostNGram.checkLocal c178M c178S 2) c178tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15603) c178trl c178trr (by decide +kernel) c178trl_closed c178trr_closed
theorem c178t_closed : every (GhostNGram.checkLocal c178M c178S 2) c178t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16322) c178tl c178tr (by decide +kernel) c178tl_closed c178tr_closed
noncomputable def c178 : VerifiedNonhalting4 := ⟨c178M,
  GhostNGram.check_neverHalts c178M c178S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c178t_closed)⟩
noncomputable def c179M : Machine 4 := unpackMachine4 12679093217
noncomputable def c179tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x37000dcc3c4f0f1fc3c7c031003c7c030000c0c030300c430f1
noncomputable def c179tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0ccc00ff0338c0330c0cff00e00338300e0c30b30c23c038c0ce
noncomputable def c179t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c179tl c179tr
noncomputable def c179S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c179t⟩
theorem c179tl_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tl.values = true := by
  decide +kernel
theorem c179tr_closed : every (GhostNGram.checkLocal c179M c179S 2) c179tr.values = true := by
  decide +kernel
theorem c179t_closed : every (GhostNGram.checkLocal c179M c179S 2) c179t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c179tl c179tr (by decide +kernel) c179tl_closed c179tr_closed
noncomputable def c179 : VerifiedNonhalting4 := ⟨c179M,
  GhostNGram.check_neverHalts c179M c179S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c179t_closed)⟩
noncomputable def c180M : Machine 4 := unpackMachine4 15239093217
noncomputable def c180tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf13033400f1303c40cf10ccc33330000c3303000cc0c031
noncomputable def c180tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300fc330eccc38c033cc308300e3333730020c30b300e
noncomputable def c180t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c180tl c180tr
noncomputable def c180S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c180t⟩
theorem c180tl_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tl.values = true := by
  decide +kernel
theorem c180tr_closed : every (GhostNGram.checkLocal c180M c180S 2) c180tr.values = true := by
  decide +kernel
theorem c180t_closed : every (GhostNGram.checkLocal c180M c180S 2) c180t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c180tl c180tr (by decide +kernel) c180tl_closed c180tr_closed
noncomputable def c180 : VerifiedNonhalting4 := ⟨c180M,
  GhostNGram.check_neverHalts c180M c180S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c180t_closed)⟩
noncomputable def c181M : Machine 4 := unpackMachine4 15239101217
noncomputable def c181tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c30c0c7331
noncomputable def c181tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc0ec0cccc203370cd300bcc2
noncomputable def c181t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c181tl c181tr
noncomputable def c181S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c181t⟩
theorem c181tl_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tl.values = true := by
  decide +kernel
theorem c181tr_closed : every (GhostNGram.checkLocal c181M c181S 1) c181tr.values = true := by
  decide +kernel
theorem c181t_closed : every (GhostNGram.checkLocal c181M c181S 1) c181t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c181tl c181tr (by decide +kernel) c181tl_closed c181tr_closed
noncomputable def c181 : VerifiedNonhalting4 := ⟨c181M,
  GhostNGram.check_neverHalts c181M c181S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c181t_closed)⟩
noncomputable def c182M : Machine 4 := unpackMachine4 15239117217
noncomputable def c182tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6df1ef7f001b63e3dfc006df1fc7e02d37c7f1f8006dbdef7f02d3601f1f8006dbdfc7e000000000600b0d800018001b601f1f80b4dbdfc7e0
noncomputable def c182tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a0f8fe6d000cfe3f9b40033defe6d000dc7bf9b40030f8fe6d0018f7f313400671fcc4d01540000a0400000032812a9801f31354580003e6d
noncomputable def c182tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 29460330480) c182tll c182tlr
noncomputable def c182trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3dfc99b0001c7f266caa2800981a000bcc5e8a94530000483000a00014380550f936162a8a0000c080003f933020001cc5cc080003f93616
noncomputable def c182trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x168fe6377c0030f98ddf01683e6377c0033f98ddf000cf7f373c00371fcdcf01543e62ecc0003f98bb32a8a01f270c002f1fc9d3
noncomputable def c182tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1398011858343) c182trl c182trr
noncomputable def c182t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24225840749) c182tl c182tr
noncomputable def c182S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1c7f1efe007c7f303e61fc78f8fe3def7bc0018000), (unpackWindows 7 3 5 0x2d145800aa000c55140028000), c182t⟩
theorem c182tll_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tll.values = true := by
  decide +kernel
theorem c182tlr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tlr.values = true := by
  decide +kernel
theorem c182tl_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 29460330480) c182tll c182tlr (by decide +kernel) c182tll_closed c182tlr_closed
theorem c182trl_closed : every (GhostNGram.checkLocal c182M c182S 2) c182trl.values = true := by
  decide +kernel
theorem c182trr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182trr.values = true := by
  decide +kernel
theorem c182tr_closed : every (GhostNGram.checkLocal c182M c182S 2) c182tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1398011858343) c182trl c182trr (by decide +kernel) c182trl_closed c182trr_closed
theorem c182t_closed : every (GhostNGram.checkLocal c182M c182S 2) c182t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24225840749) c182tl c182tr (by decide +kernel) c182tl_closed c182tr_closed
noncomputable def c182 : VerifiedNonhalting4 := ⟨c182M,
  GhostNGram.check_neverHalts c182M c182S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c182t_closed)⟩
noncomputable def c183M : Machine 4 := unpackMachine4 15239173217
noncomputable def c183tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff1303f73ff0300c400f1ccfc00ff0000c330300cfc03ff0
noncomputable def c183tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300fc33ce0ff38c0330c30b30c203ff4cffdcc008300e
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c183t⟩
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tl.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tr.values = true := by
  decide +kernel
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 2) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 15239181217
noncomputable def c184tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc7cf10fc73f103c70f100c0c30c0c4cf1
noncomputable def c184tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c0ffc0e333bcce330bcc203f70fd3008c0e
noncomputable def c184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c184tl c184tr
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c184t⟩
theorem c184tl_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tl.values = true := by
  decide +kernel
theorem c184tr_closed : every (GhostNGram.checkLocal c184M c184S 1) c184tr.values = true := by
  decide +kernel
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c184tl c184tr (by decide +kernel) c184tl_closed c184tr_closed
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 19079093217
noncomputable def c185tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0233c7cf100340f100c3030c0c70f1
noncomputable def c185tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff03330cc0cef308c0ef03b0ce
noncomputable def c185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c185tl c185tr
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c185t⟩
theorem c185tl_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tl.values = true := by
  decide +kernel
theorem c185tr_closed : every (GhostNGram.checkLocal c185M c185S 1) c185tr.values = true := by
  decide +kernel
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c185tl c185tr (by decide +kernel) c185tl_closed c185tr_closed
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 21639093217
noncomputable def c186tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc03330cccc00f300f0c33c30000c03030cc0c00330
noncomputable def c186tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc031ccfc03ff0cffc33cf00c3c330f00f3c033f0
noncomputable def c186tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212784) c186tlll c186tllr
noncomputable def c186tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00d333c4c3f133fc4c0f130cc4cf31003c40cf1
noncomputable def c186tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcd3333403cd30f34c0cd30c34cf0d003340ccd
noncomputable def c186tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c186tlrl c186tlrr
noncomputable def c186tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c186tll c186tlr
noncomputable def c186trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf083cc2cf30833c2cfc0830c2cc00b3c02ccc0b30c2
noncomputable def c186trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0e0cc3b330e0fc383c0ecff08300ecc03b3c0e
noncomputable def c186trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16322) c186trll c186trlr
noncomputable def c186trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf330ccccf33303ccc033cf33b33cecff38cc33
noncomputable def c186trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff303fcccff30ffcc33f33fccc03f330fccf3f
noncomputable def c186trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50163) c186trrl c186trrr
noncomputable def c186tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c186trl c186trr
noncomputable def c186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c186tl c186tr
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c186t⟩
theorem c186tlll_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tlll.values = true := by
  decide +kernel
theorem c186tllr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tllr.values = true := by
  decide +kernel
theorem c186tll_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212784) c186tlll c186tllr (by decide +kernel) c186tlll_closed c186tllr_closed
theorem c186tlrl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tlrl.values = true := by
  decide +kernel
theorem c186tlrr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tlrr.values = true := by
  decide +kernel
theorem c186tlr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c186tlrl c186tlrr (by decide +kernel) c186tlrl_closed c186tlrr_closed
theorem c186tl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c186tll c186tlr (by decide +kernel) c186tll_closed c186tlr_closed
theorem c186trll_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trll.values = true := by
  decide +kernel
theorem c186trlr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trlr.values = true := by
  decide +kernel
theorem c186trl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16322) c186trll c186trlr (by decide +kernel) c186trll_closed c186trlr_closed
theorem c186trrl_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trrl.values = true := by
  decide +kernel
theorem c186trrr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trrr.values = true := by
  decide +kernel
theorem c186trr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50163) c186trrl c186trrr (by decide +kernel) c186trrl_closed c186trrr_closed
theorem c186tr_closed : every (GhostNGram.checkLocal c186M c186S 2) c186tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c186trl c186trr (by decide +kernel) c186trl_closed c186trr_closed
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 2) c186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c186tl c186tr (by decide +kernel) c186tl_closed c186tr_closed
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
