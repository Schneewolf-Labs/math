import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c2183M : Machine 4 := unpackMachine4 1160981597
noncomputable def c2183tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6d076df1540005eb1db944d076df1540ef0007535779400030771e50000c1d463c001d4d7cac0000281da30dbd63e00540000281001cdbd63e000000001800150001da53cac00076949a30dbd63e00000003281
noncomputable def c2183tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xc79403b6f8c00280edea3779403b6f8f689b6f5446463c76deaaa689b6f54460036dbd51180001dbd716560a0000e08002800040e001c03b7dd768c00edf5d44d17ac67841b45eb19e12a0a0000e080ef1db7aaa
noncomputable def c2183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2648922054493) c2183tl c2183tr
noncomputable def c2183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1db76dea03b40038000), (unpackWindows 16 3 5 0x463c077800df958da313463689cd13001d8f29de5036844d002a00028000), c2183t⟩
theorem c2183tl_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183tl.values = true := by
  decide +kernel
theorem c2183tr_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183tr.values = true := by
  decide +kernel
theorem c2183t_closed : every (GhostNGram.checkLocal c2183M c2183S 2) c2183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2648922054493) c2183tl c2183tr (by decide +kernel) c2183tl_closed c2183tr_closed
noncomputable def c2183 : VerifiedNonhalting4 := ⟨c2183M,
  GhostNGram.check_neverHalts c2183M c2183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2183t_closed)⟩
noncomputable def c2184M : Machine 4 := unpackMachine4 1160989597
noncomputable def c2184tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f100fc7c0fc300c400f1303c3c0f0000c000f0c03c0c0fc
noncomputable def c2184tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cdc0f34000d30037c00dccfc4f3f130fc7c3f10cfc7f3f1
noncomputable def c2184tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c2184tll c2184tlr
noncomputable def c2184trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cefc33b00ce0c33b30cecc0c8300ef0f340032c00c800ce
noncomputable def c2184trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f3fcfcfffce0cfcf33f30ff3b3fcec3f38cfcef3f38ffce
noncomputable def c2184tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c2184trl c2184trr
noncomputable def c2184t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c2184tl c2184tr
noncomputable def c2184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2184t⟩
theorem c2184tll_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184tll.values = true := by
  decide +kernel
theorem c2184tlr_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184tlr.values = true := by
  decide +kernel
theorem c2184tl_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c2184tll c2184tlr (by decide +kernel) c2184tll_closed c2184tlr_closed
theorem c2184trl_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184trl.values = true := by
  decide +kernel
theorem c2184trr_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184trr.values = true := by
  decide +kernel
theorem c2184tr_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c2184trl c2184trr (by decide +kernel) c2184trl_closed c2184trr_closed
theorem c2184t_closed : every (GhostNGram.checkLocal c2184M c2184S 2) c2184t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c2184tl c2184tr (by decide +kernel) c2184tl_closed c2184tr_closed
noncomputable def c2184 : VerifiedNonhalting4 := ⟨c2184M,
  GhostNGram.check_neverHalts c2184M c2184S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2184t_closed)⟩
noncomputable def c2185M : Machine 4 := unpackMachine4 1161013597
noncomputable def c2185tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x14fb65a888964010a6c00a227b2425cbaa00074a6cbb200074a6c000059c3238000109c323800000000600000168c06000a200071614449c0103e50
noncomputable def c2185tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x30a0100006030a012f192ba9b80af192ba9b800a200000a01af569b69f104eaa7b26b5c5f89acabef0a389acabef02f569b69f10836a7b26b5c
noncomputable def c2185tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 724151484128) c2185tlll c2185tllr
noncomputable def c2185tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xa899214e71001655f5e89003838b384d0039921384d0a8838b4e710a21b2d2e31baa000036410001b2d18154e50000201db2c0000201dbb200003641
noncomputable def c2185tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xc4f1935950d105dd4dab19ab103a5b2e98d803a574fd44e1935950daf1881fbad92f18853bad94ea9b4faec98369b4faec92f1881fbad9af18853bad9
noncomputable def c2185tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 723838266525) c2185tlrl c2185tlrr
noncomputable def c2185tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 236521985) c2185tll c2185tlr
noncomputable def c2185trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0xa34655fa38910140000e02ab108536d650abe55fa3895f4655fa389105db4f6555555db4f6555b55dd4dab195f899358329a3899358329b55db4f6555
noncomputable def c2185trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x449e7b2548689640076096001459c4466001509c44668d74010507e00005931c1600010931c16906c0000e020014000100e001568c100e449c007282e
noncomputable def c2185trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5526549171714) c2185trll c2185trlr
noncomputable def c2185trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x555e9b68d3eb55e9b68d3eaf552ba8936555cfb68d3eb55cfb68d3e5f89ac37906a389ac37906105cfb68cb6105e9b68cb6c5067b2b4d62f552ba8936
noncomputable def c2185trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 11 0x8d743a57f23c505935876b001592126238d743a57ea3449d93586ab5f45acac57ea345acac57e2f192bfc176af192bfc1760abdacac57e001438b2623
noncomputable def c2185trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 9720585818446) c2185trrl c2185trrr
noncomputable def c2185tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 724151005342) c2185trl c2185trr
noncomputable def c2185t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5866343213849) c2185tl c2185tr
noncomputable def c2185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 2 7 0x8536d3daca4aea9b63ed99359ec9b2d0e95921207d09c16700105a3038b001c000), (unpackWindows 25 2 7 0x28e25f8a35d836a259b55d557af54bd5a3457d1bb22bc62f1aac4c5042af4eaaea8449c2a2105c2880014000), c2185t⟩
theorem c2185tlll_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tlll.values = true := by
  decide +kernel
theorem c2185tllr_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tllr.values = true := by
  decide +kernel
theorem c2185tll_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 724151484128) c2185tlll c2185tllr (by decide +kernel) c2185tlll_closed c2185tllr_closed
theorem c2185tlrl_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tlrl.values = true := by
  decide +kernel
theorem c2185tlrr_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tlrr.values = true := by
  decide +kernel
theorem c2185tlr_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 723838266525) c2185tlrl c2185tlrr (by decide +kernel) c2185tlrl_closed c2185tlrr_closed
theorem c2185tl_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 236521985) c2185tll c2185tlr (by decide +kernel) c2185tll_closed c2185tlr_closed
theorem c2185trll_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185trll.values = true := by
  decide +kernel
theorem c2185trlr_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185trlr.values = true := by
  decide +kernel
theorem c2185trl_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5526549171714) c2185trll c2185trlr (by decide +kernel) c2185trll_closed c2185trlr_closed
theorem c2185trrl_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185trrl.values = true := by
  decide +kernel
theorem c2185trrr_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185trrr.values = true := by
  decide +kernel
theorem c2185trr_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 9720585818446) c2185trrl c2185trrr (by decide +kernel) c2185trrl_closed c2185trrr_closed
theorem c2185tr_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 724151005342) c2185trl c2185trr (by decide +kernel) c2185trl_closed c2185trr_closed
theorem c2185t_closed : every (GhostNGram.checkLocal c2185M c2185S 1) c2185t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5866343213849) c2185tl c2185tr (by decide +kernel) c2185tl_closed c2185tr_closed
noncomputable def c2185 : VerifiedNonhalting4 := ⟨c2185M,
  GhostNGram.check_neverHalts c2185M c2185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2185t_closed)⟩
noncomputable def c2186M : Machine 4 := unpackMachine4 1161029597
noncomputable def c2186tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330c4c33130ff0cffc300c4c0fc033f00ff0000c00cf0003f0ccfc
noncomputable def c2186tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f340fcd30334cccd00f34cc0d30c340ff1003c403f130034cf0d
noncomputable def c2186tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c2186tll c2186tlr
noncomputable def c2186trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3cb33f20fccb3f32cc3c83332cccc83c320c0cb3032cf0c80f32
noncomputable def c2186trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30ffcc0fce0ff3803f30c3383ccecffc8300e0f03833ce
noncomputable def c2186tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c2186trl c2186trr
noncomputable def c2186t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c2186tl c2186tr
noncomputable def c2186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2186t⟩
theorem c2186tll_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tll.values = true := by
  decide +kernel
theorem c2186tlr_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tlr.values = true := by
  decide +kernel
theorem c2186tl_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c2186tll c2186tlr (by decide +kernel) c2186tll_closed c2186tlr_closed
theorem c2186trl_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186trl.values = true := by
  decide +kernel
theorem c2186trr_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186trr.values = true := by
  decide +kernel
theorem c2186tr_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c2186trl c2186trr (by decide +kernel) c2186trl_closed c2186trr_closed
theorem c2186t_closed : every (GhostNGram.checkLocal c2186M c2186S 2) c2186t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c2186tl c2186tr (by decide +kernel) c2186tl_closed c2186tr_closed
noncomputable def c2186 : VerifiedNonhalting4 := ⟨c2186M,
  GhostNGram.check_neverHalts c2186M c2186S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2186t_closed)⟩
noncomputable def c2187M : Machine 4 := unpackMachine4 1161037597
noncomputable def c2187tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc4c031330c4c331333f0c3fc000c003f0303f0cffc
noncomputable def c2187tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0c8c3cd03f34cfcd30334cccd03fc4030d03c3403cd
noncomputable def c2187tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2187tll c2187tlr
noncomputable def c2187trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03b33f2cffc8300ecc3c80cf2ccccb3f32003cb3cf2
noncomputable def c2187trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff303ccc3f330cfcc0c330cf380fce0ff383333
noncomputable def c2187tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c2187trl c2187trr
noncomputable def c2187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2187tl c2187tr
noncomputable def c2187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2187t⟩
theorem c2187tll_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187tll.values = true := by
  decide +kernel
theorem c2187tlr_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187tlr.values = true := by
  decide +kernel
theorem c2187tl_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2187tll c2187tlr (by decide +kernel) c2187tll_closed c2187tlr_closed
theorem c2187trl_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187trl.values = true := by
  decide +kernel
theorem c2187trr_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187trr.values = true := by
  decide +kernel
theorem c2187tr_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c2187trl c2187trr (by decide +kernel) c2187trl_closed c2187trr_closed
theorem c2187t_closed : every (GhostNGram.checkLocal c2187M c2187S 2) c2187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2187tl c2187tr (by decide +kernel) c2187tl_closed c2187tr_closed
noncomputable def c2187 : VerifiedNonhalting4 := ⟨c2187M,
  GhostNGram.check_neverHalts c2187M c2187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2187t_closed)⟩
noncomputable def c2188M : Machine 4 := unpackMachine4 1161069597
noncomputable def c2188t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfce0cfcf30320c03830ce003c4c03d000c0c0fc300c403fd
noncomputable def c2188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c2188t⟩
theorem c2188t_closed : every (GhostNGram.checkLocal c2188M c2188S 2) c2188t.values = true := by
  decide +kernel
noncomputable def c2188 : VerifiedNonhalting4 := ⟨c2188M,
  GhostNGram.check_neverHalts c2188M c2188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2188t_closed)⟩
noncomputable def c2189M : Machine 4 := unpackMachine4 1161093597
noncomputable def c2189tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd300c400f103fc43ff0000c033f003fc0c0fc
noncomputable def c2189tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f30cf380fce0ff3b303230ff40ffd33ff4300e
noncomputable def c2189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2189tl c2189tr
noncomputable def c2189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2189t⟩
theorem c2189tl_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189tl.values = true := by
  decide +kernel
theorem c2189tr_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189tr.values = true := by
  decide +kernel
theorem c2189t_closed : every (GhostNGram.checkLocal c2189M c2189S 2) c2189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2189tl c2189tr (by decide +kernel) c2189tl_closed c2189tr_closed
noncomputable def c2189 : VerifiedNonhalting4 := ⟨c2189M,
  GhostNGram.check_neverHalts c2189M c2189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2189t_closed)⟩
noncomputable def c2190M : Machine 4 := unpackMachine4 1161101597
noncomputable def c2190tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f1003c4f0f1fc3c4c031000c0c0fcf03f3c031
noncomputable def c2190tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f7c03d303f4fff1fcfc40ff10ffc7fff1
noncomputable def c2190tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c2190tll c2190tlr
noncomputable def c2190trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf38f0cefc338300e30ff7c3fdcc0cbf00e
noncomputable def c2190trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcc33f33cfccffcefcf380fce0ff3bffce
noncomputable def c2190tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c2190trl c2190trr
noncomputable def c2190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2190tl c2190tr
noncomputable def c2190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c2190t⟩
theorem c2190tll_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190tll.values = true := by
  decide +kernel
theorem c2190tlr_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190tlr.values = true := by
  decide +kernel
theorem c2190tl_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c2190tll c2190tlr (by decide +kernel) c2190tll_closed c2190tlr_closed
theorem c2190trl_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190trl.values = true := by
  decide +kernel
theorem c2190trr_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190trr.values = true := by
  decide +kernel
theorem c2190tr_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c2190trl c2190trr (by decide +kernel) c2190trl_closed c2190trr_closed
theorem c2190t_closed : every (GhostNGram.checkLocal c2190M c2190S 2) c2190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2190tl c2190tr (by decide +kernel) c2190tl_closed c2190tr_closed
noncomputable def c2190 : VerifiedNonhalting4 := ⟨c2190M,
  GhostNGram.check_neverHalts c2190M c2190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2190t_closed)⟩
noncomputable def c2191M : Machine 4 := unpackMachine4 1161109597
noncomputable def c2191tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fd03ff40ff1303f403fd03ff0c031000c00ff0303f000f1
noncomputable def c2191tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc0fce0ff3833f30ffc8300ecc0c833f203fc833ce
noncomputable def c2191t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2191tl c2191tr
noncomputable def c2191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2191t⟩
theorem c2191tl_closed : every (GhostNGram.checkLocal c2191M c2191S 2) c2191tl.values = true := by
  decide +kernel
theorem c2191tr_closed : every (GhostNGram.checkLocal c2191M c2191S 2) c2191tr.values = true := by
  decide +kernel
theorem c2191t_closed : every (GhostNGram.checkLocal c2191M c2191S 2) c2191t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2191tl c2191tr (by decide +kernel) c2191tl_closed c2191tr_closed
noncomputable def c2191 : VerifiedNonhalting4 := ⟨c2191M,
  GhostNGram.check_neverHalts c2191M c2191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2191t_closed)⟩
noncomputable def c2192M : Machine 4 := unpackMachine4 1161117597
noncomputable def c2192tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff4c0fd00ff4c3fd300c400f1000c00ff0303f00ff1
noncomputable def c2192tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff30ff3833f303fcc33cecc0c80ff20c0380fce
noncomputable def c2192t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2192tl c2192tr
noncomputable def c2192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2192t⟩
theorem c2192tl_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192tl.values = true := by
  decide +kernel
theorem c2192tr_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192tr.values = true := by
  decide +kernel
theorem c2192t_closed : every (GhostNGram.checkLocal c2192M c2192S 2) c2192t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2192tl c2192tr (by decide +kernel) c2192tl_closed c2192tr_closed
noncomputable def c2192 : VerifiedNonhalting4 := ⟨c2192M,
  GhostNGram.check_neverHalts c2192M c2192S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2192t_closed)⟩
noncomputable def c2193M : Machine 4 := unpackMachine4 10184965597
noncomputable def c2193tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3103c70310cc73310ff33fc00c00fcc3f0ffc
noncomputable def c2193tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3c3f3cfccff33fcbff230c8cf2f3c8c0e
noncomputable def c2193t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2193tl c2193tr
noncomputable def c2193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2193t⟩
theorem c2193tl_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193tl.values = true := by
  decide +kernel
theorem c2193tr_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193tr.values = true := by
  decide +kernel
theorem c2193t_closed : every (GhostNGram.checkLocal c2193M c2193S 1) c2193t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2193tl c2193tr (by decide +kernel) c2193tl_closed c2193tr_closed
noncomputable def c2193 : VerifiedNonhalting4 := ⟨c2193M,
  GhostNGram.check_neverHalts c2193M c2193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2193t_closed)⟩
noncomputable def c2194M : Machine 4 := unpackMachine4 1033133297
noncomputable def c2194tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc400c00c00f0c3c3031
noncomputable def c2194tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333038ccef33b0cdffc700d0334c32
noncomputable def c2194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2194tl c2194tr
noncomputable def c2194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2194t⟩
theorem c2194tl_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194tl.values = true := by
  decide +kernel
theorem c2194tr_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194tr.values = true := by
  decide +kernel
theorem c2194t_closed : every (GhostNGram.checkLocal c2194M c2194S 1) c2194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2194tl c2194tr (by decide +kernel) c2194tl_closed c2194tr_closed
noncomputable def c2194 : VerifiedNonhalting4 := ⟨c2194M,
  GhostNGram.check_neverHalts c2194M c2194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2194t_closed)⟩
noncomputable def c2195M : Machine 4 := unpackMachine4 1161133297
noncomputable def c2195tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f100c000cc0c70f1
noncomputable def c2195tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333038ccef3380f203370cd30cb0f2
noncomputable def c2195t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2195tl c2195tr
noncomputable def c2195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2195t⟩
theorem c2195tl_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195tl.values = true := by
  decide +kernel
theorem c2195tr_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195tr.values = true := by
  decide +kernel
theorem c2195t_closed : every (GhostNGram.checkLocal c2195M c2195S 1) c2195t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2195tl c2195tr (by decide +kernel) c2195tl_closed c2195tr_closed
noncomputable def c2195 : VerifiedNonhalting4 := ⟨c2195M,
  GhostNGram.check_neverHalts c2195M c2195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2195t_closed)⟩
noncomputable def c2196M : Machine 4 := unpackMachine4 393133397
noncomputable def c2196t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0033033730320c038c031003c4000c000c03030c003000cd
noncomputable def c2196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c2196t⟩
theorem c2196t_closed : every (GhostNGram.checkLocal c2196M c2196S 2) c2196t.values = true := by
  decide +kernel
noncomputable def c2196 : VerifiedNonhalting4 := ⟨c2196M,
  GhostNGram.check_neverHalts c2196M c2196S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2196t_closed)⟩
noncomputable def c2197M : Machine 4 := unpackMachine4 1033133397
noncomputable def c2197tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c00cf0c33c030f0000c30030c03c330f0
noncomputable def c2197tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c4c031003c40cccc003000ccc03330ccc
noncomputable def c2197tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c2197tll c2197tlr
noncomputable def c2197tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cccc03300ccc3cce0c33b30cecf338300e30f37303230334c3f130034c30d00f37300e
noncomputable def c2197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c2197tl c2197tr
noncomputable def c2197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2197t⟩
theorem c2197tll_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tll.values = true := by
  decide +kernel
theorem c2197tlr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tlr.values = true := by
  decide +kernel
theorem c2197tl_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c2197tll c2197tlr (by decide +kernel) c2197tll_closed c2197tlr_closed
theorem c2197tr_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197tr.values = true := by
  decide +kernel
theorem c2197t_closed : every (GhostNGram.checkLocal c2197M c2197S 2) c2197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c2197tl c2197tr (by decide +kernel) c2197tl_closed c2197tr_closed
noncomputable def c2197 : VerifiedNonhalting4 := ⟨c2197M,
  GhostNGram.check_neverHalts c2197M c2197S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2197t_closed)⟩
noncomputable def c2198M : Machine 4 := unpackMachine4 393133597
noncomputable def c2198tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0f1033c7033c300c400f1cccc3003c000c003300ccc0033c
noncomputable def c2198tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc33330c330eccc38c0c3cc0c8300e303340ccd33337300e
noncomputable def c2198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c2198tl c2198tr
noncomputable def c2198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2198t⟩
theorem c2198tl_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198tl.values = true := by
  decide +kernel
theorem c2198tr_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198tr.values = true := by
  decide +kernel
theorem c2198t_closed : every (GhostNGram.checkLocal c2198M c2198S 2) c2198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c2198tl c2198tr (by decide +kernel) c2198tl_closed c2198tr_closed
noncomputable def c2198 : VerifiedNonhalting4 := ⟨c2198M,
  GhostNGram.check_neverHalts c2198M c2198S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2198t_closed)⟩
noncomputable def c2199M : Machine 4 := unpackMachine4 1033133597
noncomputable def c2199tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c400f1c0ff00ffcc3ff3003cc03f00ff0000c033f00ffc003fc
noncomputable def c2199tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcccff30ff38c0f330fcf30320c0380fcd30334c3cd33f3433ce
noncomputable def c2199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2199tl c2199tr
noncomputable def c2199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2199t⟩
theorem c2199tl_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199tl.values = true := by
  decide +kernel
theorem c2199tr_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199tr.values = true := by
  decide +kernel
theorem c2199t_closed : every (GhostNGram.checkLocal c2199M c2199S 2) c2199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2199tl c2199tr (by decide +kernel) c2199tl_closed c2199tr_closed
noncomputable def c2199 : VerifiedNonhalting4 := ⟨c2199M,
  GhostNGram.check_neverHalts c2199M c2199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2199t_closed)⟩
noncomputable def c2200M : Machine 4 := unpackMachine4 11913157217
noncomputable def c2200t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f000f0c03800033000c00cd30334c031000c03030003c73032
noncomputable def c2200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c2200t⟩
theorem c2200t_closed : every (GhostNGram.checkLocal c2200M c2200S 2) c2200t.values = true := by
  decide +kernel
noncomputable def c2200 : VerifiedNonhalting4 := ⟨c2200M,
  GhostNGram.check_neverHalts c2200M c2200S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2200t_closed)⟩
noncomputable def c2201M : Machine 4 := unpackMachine4 20553157217
noncomputable def c2201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc703100c00f0c3c00f1
noncomputable def c2201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333bcce000cc32c0340cdc334c0e
noncomputable def c2201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2201tl c2201tr
noncomputable def c2201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2201t⟩
theorem c2201tl_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201tl.values = true := by
  decide +kernel
theorem c2201tr_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201tr.values = true := by
  decide +kernel
theorem c2201t_closed : every (GhostNGram.checkLocal c2201M c2201S 1) c2201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2201tl c2201tr (by decide +kernel) c2201tl_closed c2201tr_closed
noncomputable def c2201 : VerifiedNonhalting4 := ⟨c2201M,
  GhostNGram.check_neverHalts c2201M c2201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2201t_closed)⟩
noncomputable def c2202M : Machine 4 := unpackMachine4 21193157217
noncomputable def c2202tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f1c3c303100c0c3003c00f1
noncomputable def c2202tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333bcce00ccc32c0340cdc334c0e
noncomputable def c2202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2202tl c2202tr
noncomputable def c2202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2202t⟩
theorem c2202tl_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tl.values = true := by
  decide +kernel
theorem c2202tr_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202tr.values = true := by
  decide +kernel
theorem c2202t_closed : every (GhostNGram.checkLocal c2202M c2202S 1) c2202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2202tl c2202tr (by decide +kernel) c2202tl_closed c2202tr_closed
noncomputable def c2202 : VerifiedNonhalting4 := ⟨c2202M,
  GhostNGram.check_neverHalts c2202M c2202S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2202t_closed)⟩
noncomputable def c2203M : Machine 4 := unpackMachine4 21385157217
noncomputable def c2203tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1c0c40f100c00f0c3c30f1
noncomputable def c2203tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc03330cfc333038cce03370cd30cbcce
noncomputable def c2203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2203tl c2203tr
noncomputable def c2203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2203t⟩
theorem c2203tl_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203tl.values = true := by
  decide +kernel
theorem c2203tr_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203tr.values = true := by
  decide +kernel
theorem c2203t_closed : every (GhostNGram.checkLocal c2203M c2203S 1) c2203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2203tl c2203tr (by decide +kernel) c2203tl_closed c2203tr_closed
noncomputable def c2203 : VerifiedNonhalting4 := ⟨c2203M,
  GhostNGram.check_neverHalts c2203M c2203S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2203t_closed)⟩
noncomputable def c2204M : Machine 4 := unpackMachine4 23113157217
noncomputable def c2204tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300dcfc4ff1ffc70f100c303103c43f1
noncomputable def c2204tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333bcce000f0f2c334c3203c8c0e
noncomputable def c2204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2204tl c2204tr
noncomputable def c2204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2204t⟩
theorem c2204tl_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tl.values = true := by
  decide +kernel
theorem c2204tr_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204tr.values = true := by
  decide +kernel
theorem c2204t_closed : every (GhostNGram.checkLocal c2204M c2204S 1) c2204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2204tl c2204tr (by decide +kernel) c2204tl_closed c2204tr_closed
noncomputable def c2204 : VerifiedNonhalting4 := ⟨c2204M,
  GhostNGram.check_neverHalts c2204M c2204S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2204t_closed)⟩
noncomputable def c2205M : Machine 4 := unpackMachine4 23753157217
noncomputable def c2205tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0373f13fc7ff103c70f100c0c30c0c43f1
noncomputable def c2205tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333bcce00cf0f2c334c3203c8c0e
noncomputable def c2205t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2205tl c2205tr
noncomputable def c2205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2205t⟩
theorem c2205tl_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205tl.values = true := by
  decide +kernel
theorem c2205tr_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205tr.values = true := by
  decide +kernel
theorem c2205t_closed : every (GhostNGram.checkLocal c2205M c2205S 1) c2205t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2205tl c2205tr (by decide +kernel) c2205tl_closed c2205tr_closed
noncomputable def c2205 : VerifiedNonhalting4 := ⟨c2205M,
  GhostNGram.check_neverHalts c2205M c2205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2205t_closed)⟩
noncomputable def c2206M : Machine 4 := unpackMachine4 24713157217
noncomputable def c2206tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0cd03334c0f1033c4ccf1cccc0c031000c003300ccc000f1
noncomputable def c2206tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fc0cfc0cc33330f003f0cc3b330ecc0c8300ecc038c0c3
noncomputable def c2206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c2206tl c2206tr
noncomputable def c2206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2206t⟩
theorem c2206tl_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206tl.values = true := by
  decide +kernel
theorem c2206tr_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206tr.values = true := by
  decide +kernel
theorem c2206t_closed : every (GhostNGram.checkLocal c2206M c2206S 2) c2206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c2206tl c2206tr (by decide +kernel) c2206tl_closed c2206tr_closed
noncomputable def c2206 : VerifiedNonhalting4 := ⟨c2206M,
  GhostNGram.check_neverHalts c2206M c2206S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2206t_closed)⟩
noncomputable def c2207M : Machine 4 := unpackMachine4 25353157217
noncomputable def c2207tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f37303230334c3cd03f34c031003c40ff0000c033f00ffc00ff1
noncomputable def c2207tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff0fffc03fc03ffc0ffc0ff333fccc0f30cf383fce30fcf003f
noncomputable def c2207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2207tl c2207tr
noncomputable def c2207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2207t⟩
theorem c2207tl_closed : every (GhostNGram.checkLocal c2207M c2207S 2) c2207tl.values = true := by
  decide +kernel
theorem c2207tr_closed : every (GhostNGram.checkLocal c2207M c2207S 2) c2207tr.values = true := by
  decide +kernel
theorem c2207t_closed : every (GhostNGram.checkLocal c2207M c2207S 2) c2207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2207tl c2207tr (by decide +kernel) c2207tl_closed c2207tr_closed
noncomputable def c2207 : VerifiedNonhalting4 := ⟨c2207M,
  GhostNGram.check_neverHalts c2207M c2207S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2207t_closed)⟩
noncomputable def c2208M : Machine 4 := unpackMachine4 9173217
noncomputable def c2208tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c400f1303c73330000c003300ccc0c031
noncomputable def c2208tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc3b300e0cc3b3032303340ccd33334300e
noncomputable def c2208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c2208tl c2208tr
noncomputable def c2208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2208t⟩
theorem c2208tl_closed : every (GhostNGram.checkLocal c2208M c2208S 2) c2208tl.values = true := by
  decide +kernel
theorem c2208tr_closed : every (GhostNGram.checkLocal c2208M c2208S 2) c2208tr.values = true := by
  decide +kernel
theorem c2208t_closed : every (GhostNGram.checkLocal c2208M c2208S 2) c2208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c2208tl c2208tr (by decide +kernel) c2208tl_closed c2208tr_closed
noncomputable def c2208 : VerifiedNonhalting4 := ⟨c2208M,
  GhostNGram.check_neverHalts c2208M c2208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2208t_closed)⟩
noncomputable def c2209M : Machine 4 := unpackMachine4 73197217
noncomputable def c2209tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff1ffc43f133c7cf1cfc703103c40f000c3030c3c30f1
noncomputable def c2209tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf03fc0c303300fc03cc0fc0e3338c3203370cd303bcce
noncomputable def c2209t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2209tl c2209tr
noncomputable def c2209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2209t⟩
theorem c2209tl_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209tl.values = true := by
  decide +kernel
theorem c2209tr_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209tr.values = true := by
  decide +kernel
theorem c2209t_closed : every (GhostNGram.checkLocal c2209M c2209S 1) c2209t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2209tl c2209tr (by decide +kernel) c2209tl_closed c2209tr_closed
noncomputable def c2209 : VerifiedNonhalting4 := ⟨c2209M,
  GhostNGram.check_neverHalts c2209M c2209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2209t_closed)⟩
noncomputable def c2210M : Machine 4 := unpackMachine4 137197217
noncomputable def c2210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0cc323038303c3c40cd00c303103c70cd
noncomputable def c2210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2210t⟩
theorem c2210t_closed : every (GhostNGram.checkLocal c2210M c2210S 1) c2210t.values = true := by
  decide +kernel
noncomputable def c2210 : VerifiedNonhalting4 := ⟨c2210M,
  GhostNGram.check_neverHalts c2210M c2210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2210t_closed)⟩
noncomputable def c2211M : Machine 4 := unpackMachine4 201197217
noncomputable def c2211tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc337ff1cfc4ff1c034cf1f3c40f100c3031c3c43f1
noncomputable def c2211tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf03fc0c303300fc03cc0fc0e333b0f230c80f2303bcce
noncomputable def c2211t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2211tl c2211tr
noncomputable def c2211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2211t⟩
theorem c2211tl_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211tl.values = true := by
  decide +kernel
theorem c2211tr_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211tr.values = true := by
  decide +kernel
theorem c2211t_closed : every (GhostNGram.checkLocal c2211M c2211S 1) c2211t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2211tl c2211tr (by decide +kernel) c2211tl_closed c2211tr_closed
noncomputable def c2211 : VerifiedNonhalting4 := ⟨c2211M,
  GhostNGram.check_neverHalts c2211M c2211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2211t_closed)⟩
noncomputable def c2212M : Machine 4 := unpackMachine4 1545197217
noncomputable def c2212t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30c00f3c0c303cc0c0c330c80cdc3340f100c3031c3c4c0e
noncomputable def c2212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2212t⟩
theorem c2212t_closed : every (GhostNGram.checkLocal c2212M c2212S 1) c2212t.values = true := by
  decide +kernel
noncomputable def c2212 : VerifiedNonhalting4 := ⟨c2212M,
  GhostNGram.check_neverHalts c2212M c2212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2212t_closed)⟩
noncomputable def c2213M : Machine 4 := unpackMachine4 7945197217
noncomputable def c2213tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd33c7cf103340f100c3030c0c70f1
noncomputable def c2213tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc0c0c3c30f303303bc0e0c0cf03
noncomputable def c2213t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2213tl c2213tr
noncomputable def c2213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2213t⟩
theorem c2213tl_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213tl.values = true := by
  decide +kernel
theorem c2213tr_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213tr.values = true := by
  decide +kernel
theorem c2213t_closed : every (GhostNGram.checkLocal c2213M c2213S 1) c2213t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2213tl c2213tr (by decide +kernel) c2213tl_closed c2213tr_closed
noncomputable def c2213 : VerifiedNonhalting4 := ⟨c2213M,
  GhostNGram.check_neverHalts c2213M c2213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2213t_closed)⟩
noncomputable def c2214M : Machine 4 := unpackMachine4 14345197217
noncomputable def c2214t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f030f0c3cc0cc0e0c0cf03c3370f1033703100c0c3003c4c32
noncomputable def c2214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2214t⟩
theorem c2214t_closed : every (GhostNGram.checkLocal c2214M c2214S 1) c2214t.values = true := by
  decide +kernel
noncomputable def c2214 : VerifiedNonhalting4 := ⟨c2214M,
  GhostNGram.check_neverHalts c2214M c2214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2214t_closed)⟩
noncomputable def c2215M : Machine 4 := unpackMachine4 20745197217
noncomputable def c2215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc334c32c034ff1ffc40cd0fc40f1c3c70f000c00f0c0c73f1
noncomputable def c2215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c300fff03cc0cf03030cc03f00c003333bccec00c303
noncomputable def c2215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2215tl c2215tr
noncomputable def c2215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2215t⟩
theorem c2215tl_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tl.values = true := by
  decide +kernel
theorem c2215tr_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215tr.values = true := by
  decide +kernel
theorem c2215t_closed : every (GhostNGram.checkLocal c2215M c2215S 1) c2215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2215tl c2215tr (by decide +kernel) c2215tl_closed c2215tr_closed
noncomputable def c2215 : VerifiedNonhalting4 := ⟨c2215M,
  GhostNGram.check_neverHalts c2215M c2215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2215t_closed)⟩
noncomputable def c2216M : Machine 4 := unpackMachine4 393197237
noncomputable def c2216tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf1300c400f1303c40c0c000c00330c0cc0cc0c
noncomputable def c2216tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0f330e0cc0f300e3033730320c038330e
noncomputable def c2216t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c2216tl c2216tr
noncomputable def c2216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2216t⟩
theorem c2216tl_closed : every (GhostNGram.checkLocal c2216M c2216S 2) c2216tl.values = true := by
  decide +kernel
theorem c2216tr_closed : every (GhostNGram.checkLocal c2216M c2216S 2) c2216tr.values = true := by
  decide +kernel
theorem c2216t_closed : every (GhostNGram.checkLocal c2216M c2216S 2) c2216t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c2216tl c2216tr (by decide +kernel) c2216tl_closed c2216tr_closed
noncomputable def c2216 : VerifiedNonhalting4 := ⟨c2216M,
  GhostNGram.check_neverHalts c2216M c2216S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2216t_closed)⟩
noncomputable def c2217M : Machine 4 := unpackMachine4 393197257
noncomputable def c2217tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33f34c3cd03f34cccd003c4c0cd00f340f3100cc4c331300c40030030c00c0c330c4cf31
noncomputable def c2217tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0c330303c0c300e0ffcb3ff20f03833f20f3cb3cf20c3cb3c32ccccb3f32cc3cb33f2
noncomputable def c2217t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2217tl c2217tr
noncomputable def c2217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2217t⟩
theorem c2217tl_closed : every (GhostNGram.checkLocal c2217M c2217S 2) c2217tl.values = true := by
  decide +kernel
theorem c2217tr_closed : every (GhostNGram.checkLocal c2217M c2217S 2) c2217tr.values = true := by
  decide +kernel
theorem c2217t_closed : every (GhostNGram.checkLocal c2217M c2217S 2) c2217t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2217tl c2217tr (by decide +kernel) c2217tl_closed c2217tr_closed
noncomputable def c2217 : VerifiedNonhalting4 := ⟨c2217M,
  GhostNGram.check_neverHalts c2217M c2217S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2217t_closed)⟩
noncomputable def c2218M : Machine 4 := unpackMachine4 393197277
noncomputable def c2218tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cd303c40cf1333c4c031000c00c0c3303000f1
noncomputable def c2218tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0f330e0cc0f300e00ccb03320c038330e
noncomputable def c2218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2218tl c2218tr
noncomputable def c2218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2218t⟩
theorem c2218tl_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218tl.values = true := by
  decide +kernel
theorem c2218tr_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218tr.values = true := by
  decide +kernel
theorem c2218t_closed : every (GhostNGram.checkLocal c2218M c2218S 2) c2218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2218tl c2218tr (by decide +kernel) c2218tl_closed c2218tr_closed
noncomputable def c2218 : VerifiedNonhalting4 := ⟨c2218M,
  GhostNGram.check_neverHalts c2218M c2218S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2218t_closed)⟩
noncomputable def c2219M : Machine 4 := unpackMachine4 393197297
noncomputable def c2219tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfcdcc0c8cccd003c4c0cd30f34cc3130cc40c0c000c00c30300c4cf31
noncomputable def c2219tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c3f030f03803030cc0f33f2cffcb30f2ccccb3f32cf3c8300e
noncomputable def c2219t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2219tl c2219tr
noncomputable def c2219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2219t⟩
theorem c2219tl_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219tl.values = true := by
  decide +kernel
theorem c2219tr_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219tr.values = true := by
  decide +kernel
theorem c2219t_closed : every (GhostNGram.checkLocal c2219M c2219S 2) c2219t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2219tl c2219tr (by decide +kernel) c2219tl_closed c2219tr_closed
noncomputable def c2219 : VerifiedNonhalting4 := ⟨c2219M,
  GhostNGram.check_neverHalts c2219M c2219S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2219t_closed)⟩
noncomputable def c2220M : Machine 4 := unpackMachine4 393197337
noncomputable def c2220tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cd33f3400f130334cccd330c4c331000c00c0c300c4cf31
noncomputable def c2220tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33030fc0f3ff20c0383c0ecc3cb3cf2cf0cb3332cfccb33f2
noncomputable def c2220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2220tl c2220tr
noncomputable def c2220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2220t⟩
theorem c2220tl_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220tl.values = true := by
  decide +kernel
theorem c2220tr_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220tr.values = true := by
  decide +kernel
theorem c2220t_closed : every (GhostNGram.checkLocal c2220M c2220S 2) c2220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2220tl c2220tr (by decide +kernel) c2220tl_closed c2220tr_closed
noncomputable def c2220 : VerifiedNonhalting4 := ⟨c2220M,
  GhostNGram.check_neverHalts c2220M c2220S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2220t_closed)⟩
noncomputable def c2221M : Machine 4 := unpackMachine4 393197357
noncomputable def c2221tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f34cfcd3033400f100334cccd30cc4c031330c40c0c000c00c30000c4cf31
noncomputable def c2221tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0c3f030f03b3ff20c0380303cf3cb3f32cc3cb3c32cc0c83c32ccccb33f2
noncomputable def c2221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c2221tl c2221tr
noncomputable def c2221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2221t⟩
theorem c2221tl_closed : every (GhostNGram.checkLocal c2221M c2221S 2) c2221tl.values = true := by
  decide +kernel
theorem c2221tr_closed : every (GhostNGram.checkLocal c2221M c2221S 2) c2221tr.values = true := by
  decide +kernel
theorem c2221t_closed : every (GhostNGram.checkLocal c2221M c2221S 2) c2221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c2221tl c2221tr (by decide +kernel) c2221tl_closed c2221tr_closed
noncomputable def c2221 : VerifiedNonhalting4 := ⟨c2221M,
  GhostNGram.check_neverHalts c2221M c2221S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2221t_closed)⟩
noncomputable def c2222M : Machine 4 := unpackMachine4 393197377
noncomputable def c2222tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f34003230334cccd30f34c33133cc4c031000c00c0c330c400f1
noncomputable def c2222tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33030fc0f3ff20c0383c0ecc3cb3cf2cf0cb3332cfccb33f2
noncomputable def c2222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2222tl c2222tr
noncomputable def c2222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2222t⟩
theorem c2222tl_closed : every (GhostNGram.checkLocal c2222M c2222S 2) c2222tl.values = true := by
  decide +kernel
theorem c2222tr_closed : every (GhostNGram.checkLocal c2222M c2222S 2) c2222tr.values = true := by
  decide +kernel
theorem c2222t_closed : every (GhostNGram.checkLocal c2222M c2222S 2) c2222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2222tl c2222tr (by decide +kernel) c2222tl_closed c2222tr_closed
noncomputable def c2222 : VerifiedNonhalting4 := ⟨c2222M,
  GhostNGram.check_neverHalts c2222M c2222S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2222t_closed)⟩
noncomputable def c2223M : Machine 4 := unpackMachine4 393197397
noncomputable def c2223tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f37303230334cccd30f34c33133cc4c031000c00c0c330c400f1
noncomputable def c2223tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33030fc0c300e0f0380003cf3cb33f2ccccb3f32cc3cb3ff2
noncomputable def c2223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2223tl c2223tr
noncomputable def c2223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2223t⟩
theorem c2223tl_closed : every (GhostNGram.checkLocal c2223M c2223S 2) c2223tl.values = true := by
  decide +kernel
theorem c2223tr_closed : every (GhostNGram.checkLocal c2223M c2223S 2) c2223tr.values = true := by
  decide +kernel
theorem c2223t_closed : every (GhostNGram.checkLocal c2223M c2223S 2) c2223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2223tl c2223tr (by decide +kernel) c2223tl_closed c2223tr_closed
noncomputable def c2223 : VerifiedNonhalting4 := ⟨c2223M,
  GhostNGram.check_neverHalts c2223M c2223S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2223t_closed)⟩
noncomputable def c2224M : Machine 4 := unpackMachine4 393197437
noncomputable def c2224tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33334c3cd30334cf31003c40ccd330c40c3c300c43330000c00c300fcc0c331
noncomputable def c2224tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33030fc0c3c0ecffc8300e00c0f30f2cf3cb3332cc0cb3c32cfccb33f2
noncomputable def c2224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c2224tl c2224tr
noncomputable def c2224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2224t⟩
theorem c2224tl_closed : every (GhostNGram.checkLocal c2224M c2224S 2) c2224tl.values = true := by
  decide +kernel
theorem c2224tr_closed : every (GhostNGram.checkLocal c2224M c2224S 2) c2224tr.values = true := by
  decide +kernel
theorem c2224t_closed : every (GhostNGram.checkLocal c2224M c2224S 2) c2224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c2224tl c2224tr (by decide +kernel) c2224tl_closed c2224tr_closed
noncomputable def c2224 : VerifiedNonhalting4 := ⟨c2224M,
  GhostNGram.check_neverHalts c2224M c2224S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2224t_closed)⟩
noncomputable def c2225M : Machine 4 := unpackMachine4 393197477
noncomputable def c2225tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f37303233334c0cd03334c3cd33cc4cc3130cc40c3c000c00c30300c400f1
noncomputable def c2225tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33030fc0c3c0ecffc8300e00c0f30f2cf3c83f320cccb3332cfccb33f2
noncomputable def c2225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2225tl c2225tr
noncomputable def c2225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2225t⟩
theorem c2225tl_closed : every (GhostNGram.checkLocal c2225M c2225S 2) c2225tl.values = true := by
  decide +kernel
theorem c2225tr_closed : every (GhostNGram.checkLocal c2225M c2225S 2) c2225tr.values = true := by
  decide +kernel
theorem c2225t_closed : every (GhostNGram.checkLocal c2225M c2225S 2) c2225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2225tl c2225tr (by decide +kernel) c2225tl_closed c2225tr_closed
noncomputable def c2225 : VerifiedNonhalting4 := ⟨c2225M,
  GhostNGram.check_neverHalts c2225M c2225S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2225t_closed)⟩
noncomputable def c2226M : Machine 4 := unpackMachine4 393197497
noncomputable def c2226t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0f30320c03800f1000c00c3c300c4c0cd
noncomputable def c2226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c2226t⟩
theorem c2226t_closed : every (GhostNGram.checkLocal c2226M c2226S 2) c2226t.values = true := by
  decide +kernel
noncomputable def c2226 : VerifiedNonhalting4 := ⟨c2226M,
  GhostNGram.check_neverHalts c2226M c2226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2226t_closed)⟩
noncomputable def c2227M : Machine 4 := unpackMachine4 393197537
noncomputable def c2227tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc4cc3130cc40c3c000c000f0000f0c031
noncomputable def c2227tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f34c0cd33334c30d00fc4c00d33034cf0d
noncomputable def c2227tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2227tll c2227tlr
noncomputable def c2227tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0c3c030cc0c3cce0f03830ce0c00f3ff2cf3cb33f2cfccb3032cf0cb3332cc3c8300e
noncomputable def c2227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c2227tl c2227tr
noncomputable def c2227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2227t⟩
theorem c2227tll_closed : every (GhostNGram.checkLocal c2227M c2227S 2) c2227tll.values = true := by
  decide +kernel
theorem c2227tlr_closed : every (GhostNGram.checkLocal c2227M c2227S 2) c2227tlr.values = true := by
  decide +kernel
theorem c2227tl_closed : every (GhostNGram.checkLocal c2227M c2227S 2) c2227tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2227tll c2227tlr (by decide +kernel) c2227tll_closed c2227tlr_closed
theorem c2227tr_closed : every (GhostNGram.checkLocal c2227M c2227S 2) c2227tr.values = true := by
  decide +kernel
theorem c2227t_closed : every (GhostNGram.checkLocal c2227M c2227S 2) c2227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c2227tl c2227tr (by decide +kernel) c2227tl_closed c2227tr_closed
noncomputable def c2227 : VerifiedNonhalting4 := ⟨c2227M,
  GhostNGram.check_neverHalts c2227M c2227S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2227t_closed)⟩
noncomputable def c2228M : Machine 4 := unpackMachine4 393197557
noncomputable def c2228tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3cd33f3400f130334cccd330c4c331000c00c3c300c4cf31
noncomputable def c2228tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33030fc0f3ff20c0383c0ecc3cb3cf2cf0cb3332cfccb33f2
noncomputable def c2228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2228tl c2228tr
noncomputable def c2228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2228t⟩
theorem c2228tl_closed : every (GhostNGram.checkLocal c2228M c2228S 2) c2228tl.values = true := by
  decide +kernel
theorem c2228tr_closed : every (GhostNGram.checkLocal c2228M c2228S 2) c2228tr.values = true := by
  decide +kernel
theorem c2228t_closed : every (GhostNGram.checkLocal c2228M c2228S 2) c2228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2228tl c2228tr (by decide +kernel) c2228tl_closed c2228tr_closed
noncomputable def c2228 : VerifiedNonhalting4 := ⟨c2228M,
  GhostNGram.check_neverHalts c2228M c2228S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2228t_closed)⟩
noncomputable def c2229M : Machine 4 := unpackMachine4 393197577
noncomputable def c2229tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4c33133cc4c031000c0003c030f0cc31
noncomputable def c2229tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f34cccd30f34cf0d30034cc0d30c34c0cd
noncomputable def c2229tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c2229tll c2229tlr
noncomputable def c2229tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0c3c030cc0c3cce0f03830ce0c00f3ff2cf3cb33f2003cb3c32ccccb3f32cc3c8300e
noncomputable def c2229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2229tl c2229tr
noncomputable def c2229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2229t⟩
theorem c2229tll_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229tll.values = true := by
  decide +kernel
theorem c2229tlr_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229tlr.values = true := by
  decide +kernel
theorem c2229tl_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c2229tll c2229tlr (by decide +kernel) c2229tll_closed c2229tlr_closed
theorem c2229tr_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229tr.values = true := by
  decide +kernel
theorem c2229t_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2229tl c2229tr (by decide +kernel) c2229tl_closed c2229tr_closed
noncomputable def c2229 : VerifiedNonhalting4 := ⟨c2229M,
  GhostNGram.check_neverHalts c2229M c2229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2229t_closed)⟩
noncomputable def c2230M : Machine 4 := unpackMachine4 393197597
noncomputable def c2230tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf1003c4c0f130cc4c031330c4cf3100cf00c3c330f0003c000c00330300f0c33c
noncomputable def c2230tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccccb3f32cc0c8c3cd33f373c3230334c30d33c34c00d30fc4cff133034cccd
noncomputable def c2230tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c2230tll c2230tlr
noncomputable def c2230trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf33b33cecfc3b330e0fc3b30cecf03b300e0f03b3ff2cf3cb33f20c038330e
noncomputable def c2230trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf30f3cc3cc30c00c30c30c0cc30fc0c3303ccc0c3c030c00f3003cf00f3f03
noncomputable def c2230tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c2230trl c2230trr
noncomputable def c2230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2230tl c2230tr
noncomputable def c2230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2230t⟩
theorem c2230tll_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230tll.values = true := by
  decide +kernel
theorem c2230tlr_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230tlr.values = true := by
  decide +kernel
theorem c2230tl_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c2230tll c2230tlr (by decide +kernel) c2230tll_closed c2230tlr_closed
theorem c2230trl_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230trl.values = true := by
  decide +kernel
theorem c2230trr_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230trr.values = true := by
  decide +kernel
theorem c2230tr_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c2230trl c2230trr (by decide +kernel) c2230trl_closed c2230trr_closed
theorem c2230t_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2230tl c2230tr (by decide +kernel) c2230tl_closed c2230tr_closed
noncomputable def c2230 : VerifiedNonhalting4 := ⟨c2230M,
  GhostNGram.check_neverHalts c2230M c2230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2230t_closed)⟩
noncomputable def c2231M : Machine 4 := unpackMachine4 457197217
noncomputable def c2231tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0c8c3cd33f340ccd00334c0cd3333400f130cc4cf31030c40030000c4c031330c40c0d
noncomputable def c2231tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0c03030cc0c3c0ecffc8300e0000f3cf2cfccb30f2cccc83c32cf0c833320fccb33f2
noncomputable def c2231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2231tl c2231tr
noncomputable def c2231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2231t⟩
theorem c2231tl_closed : every (GhostNGram.checkLocal c2231M c2231S 2) c2231tl.values = true := by
  decide +kernel
theorem c2231tr_closed : every (GhostNGram.checkLocal c2231M c2231S 2) c2231tr.values = true := by
  decide +kernel
theorem c2231t_closed : every (GhostNGram.checkLocal c2231M c2231S 2) c2231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2231tl c2231tr (by decide +kernel) c2231tl_closed c2231tr_closed
noncomputable def c2231 : VerifiedNonhalting4 := ⟨c2231M,
  GhostNGram.check_neverHalts c2231M c2231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2231t_closed)⟩
noncomputable def c2232M : Machine 4 := unpackMachine4 521197217
noncomputable def c2232tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c8cfcdcc0c8c3cd3333403cd03f3400f103cc4cf3100cc40030300c4cc3130cc4c0cd
noncomputable def c2232tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0c330303c0c0c0ecffc8300e0f03b33f2cf3c833f2cc3cb3332cfcc830f20f3c83ff2
noncomputable def c2232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2232tl c2232tr
noncomputable def c2232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2232t⟩
theorem c2232tl_closed : every (GhostNGram.checkLocal c2232M c2232S 2) c2232tl.values = true := by
  decide +kernel
theorem c2232tr_closed : every (GhostNGram.checkLocal c2232M c2232S 2) c2232tr.values = true := by
  decide +kernel
theorem c2232t_closed : every (GhostNGram.checkLocal c2232M c2232S 2) c2232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2232tl c2232tr (by decide +kernel) c2232tl_closed c2232tr_closed
noncomputable def c2232 : VerifiedNonhalting4 := ⟨c2232M,
  GhostNGram.check_neverHalts c2232M c2232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2232t_closed)⟩
noncomputable def c2233M : Machine 4 := unpackMachine4 8265197217
noncomputable def c2233tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfcdcc0c8c0cd33334c3cd30cc4cf31000c0c031330c400f1
noncomputable def c2233tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f030303c300e0f0383303cf3cb33f2ccccb3f32cc3cb3ff2
noncomputable def c2233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2233tl c2233tr
noncomputable def c2233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2233t⟩
theorem c2233tl_closed : every (GhostNGram.checkLocal c2233M c2233S 2) c2233tl.values = true := by
  decide +kernel
theorem c2233tr_closed : every (GhostNGram.checkLocal c2233M c2233S 2) c2233tr.values = true := by
  decide +kernel
theorem c2233t_closed : every (GhostNGram.checkLocal c2233M c2233S 2) c2233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2233tl c2233tr (by decide +kernel) c2233tl_closed c2233tr_closed
noncomputable def c2233 : VerifiedNonhalting4 := ⟨c2233M,
  GhostNGram.check_neverHalts c2233M c2233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2233t_closed)⟩
noncomputable def c2234M : Machine 4 := unpackMachine4 21065197217
noncomputable def c2234tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc4cf31003c4cc31000c000f0300c4c331
noncomputable def c2234tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0c8c3cd33f34c0cd33034c30d33c34cccd
noncomputable def c2234tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c2234tll c2234tlr
noncomputable def c2234tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc3f03000fc3c030f33830030cc0c3c0ecffc8300ecf3cb3332cfccb30f2ccfc830ce
noncomputable def c2234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2234tl c2234tr
noncomputable def c2234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2234t⟩
theorem c2234tll_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234tll.values = true := by
  decide +kernel
theorem c2234tlr_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234tlr.values = true := by
  decide +kernel
theorem c2234tl_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c2234tll c2234tlr (by decide +kernel) c2234tll_closed c2234tlr_closed
theorem c2234tr_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234tr.values = true := by
  decide +kernel
theorem c2234t_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2234tl c2234tr (by decide +kernel) c2234tl_closed c2234tr_closed
noncomputable def c2234 : VerifiedNonhalting4 := ⟨c2234M,
  GhostNGram.check_neverHalts c2234M c2234S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2234t_closed)⟩
noncomputable def c2235M : Machine 4 := unpackMachine4 8393197217
noncomputable def c2235tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30334cccd330c4cf31003c4f3f03ffc0f0f0000c00c303f3c0c031
noncomputable def c2235tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccc0f0f0c0383c0e0cccf3f32ccfcb303233f343fcdcf0cb3ff2
noncomputable def c2235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c2235tl c2235tr
noncomputable def c2235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2235t⟩
theorem c2235tl_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235tl.values = true := by
  decide +kernel
theorem c2235tr_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235tr.values = true := by
  decide +kernel
theorem c2235t_closed : every (GhostNGram.checkLocal c2235M c2235S 2) c2235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c2235tl c2235tr (by decide +kernel) c2235tl_closed c2235tr_closed
noncomputable def c2235 : VerifiedNonhalting4 := ⟨c2235M,
  GhostNGram.check_neverHalts c2235M c2235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2235t_closed)⟩
noncomputable def c2236M : Machine 4 := unpackMachine4 21193197217
noncomputable def c2236tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc30d33c3403f1300c400f130034f0f0033c0f330000c0f0303fcc0fcf0
noncomputable def c2236tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc0f3f0c0cc3c330cccc300e0c33833cd0c3343ccdcc0c83cce
noncomputable def c2236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c2236tl c2236tr
noncomputable def c2236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c2236t⟩
theorem c2236tl_closed : every (GhostNGram.checkLocal c2236M c2236S 2) c2236tl.values = true := by
  decide +kernel
theorem c2236tr_closed : every (GhostNGram.checkLocal c2236M c2236S 2) c2236tr.values = true := by
  decide +kernel
theorem c2236t_closed : every (GhostNGram.checkLocal c2236M c2236S 2) c2236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c2236tl c2236tr (by decide +kernel) c2236tl_closed c2236tr_closed
noncomputable def c2236 : VerifiedNonhalting4 := ⟨c2236M,
  GhostNGram.check_neverHalts c2236M c2236S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2236t_closed)⟩
noncomputable def c2237M : Machine 4 := unpackMachine4 777197217
noncomputable def c2237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccccf33f038c3230383330334cf1f3c40f100c3031c3c70cd
noncomputable def c2237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2237t⟩
theorem c2237t_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237t.values = true := by
  decide +kernel
noncomputable def c2237 : VerifiedNonhalting4 := ⟨c2237M,
  GhostNGram.check_neverHalts c2237M c2237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2237t_closed)⟩
noncomputable def c2238M : Machine 4 := unpackMachine4 8521197217
noncomputable def c2238tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3730323333433cd33f34cf31003c4c031000c00c30330c4c0cd
noncomputable def c2238tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccc0f0f0c0383c0e0ccccf3f2cffc8fcf2cfcc8f0f2ccfc8fff2
noncomputable def c2238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2238tl c2238tr
noncomputable def c2238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2238t⟩
theorem c2238tl_closed : every (GhostNGram.checkLocal c2238M c2238S 2) c2238tl.values = true := by
  decide +kernel
theorem c2238tr_closed : every (GhostNGram.checkLocal c2238M c2238S 2) c2238tr.values = true := by
  decide +kernel
theorem c2238t_closed : every (GhostNGram.checkLocal c2238M c2238S 2) c2238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2238tl c2238tr (by decide +kernel) c2238tl_closed c2238tr_closed
noncomputable def c2238 : VerifiedNonhalting4 := ⟨c2238M,
  GhostNGram.check_neverHalts c2238M c2238S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2238t_closed)⟩
noncomputable def c2239M : Machine 4 := unpackMachine4 21321197217
noncomputable def c2239tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cdcc0c830cd33c34c0cd0f33403f130034c031000c00cf0003c4c30d
noncomputable def c2239tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc0f3f0c0cc3c330cccc300e0c338f0f23ccc8ff323f3c83cce
noncomputable def c2239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2239tl c2239tr
noncomputable def c2239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c2239t⟩
theorem c2239tl_closed : every (GhostNGram.checkLocal c2239M c2239S 2) c2239tl.values = true := by
  decide +kernel
theorem c2239tr_closed : every (GhostNGram.checkLocal c2239M c2239S 2) c2239tr.values = true := by
  decide +kernel
theorem c2239t_closed : every (GhostNGram.checkLocal c2239M c2239S 2) c2239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2239tl c2239tr (by decide +kernel) c2239tl_closed c2239tr_closed
noncomputable def c2239 : VerifiedNonhalting4 := ⟨c2239M,
  GhostNGram.check_neverHalts c2239M c2239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2239t_closed)⟩
noncomputable def c2240M : Machine 4 := unpackMachine4 2185197217
noncomputable def c2240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd33c7cf103340f100c3030c0c70f1
noncomputable def c2240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ffccccf3f3cf333303bc0e0cccf33
noncomputable def c2240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2240tl c2240tr
noncomputable def c2240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2240t⟩
theorem c2240tl_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tl.values = true := by
  decide +kernel
theorem c2240tr_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tr.values = true := by
  decide +kernel
theorem c2240t_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2240tl c2240tr (by decide +kernel) c2240tl_closed c2240tr_closed
noncomputable def c2240 : VerifiedNonhalting4 := ⟨c2240M,
  GhostNGram.check_neverHalts c2240M c2240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2240t_closed)⟩
noncomputable def c2241M : Machine 4 := unpackMachine4 1033197237
noncomputable def c2241t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcccc30ce0c0cf303230034c0cd0c03800f103330c03100c300030003c0000c0033003f1
noncomputable def c2241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c2241t⟩
theorem c2241t_closed : every (GhostNGram.checkLocal c2241M c2241S 2) c2241t.values = true := by
  decide +kernel
noncomputable def c2241 : VerifiedNonhalting4 := ⟨c2241M,
  GhostNGram.check_neverHalts c2241M c2241S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2241t_closed)⟩
noncomputable def c2242M : Machine 4 := unpackMachine4 1033197257
noncomputable def c2242tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc4c33133cc400f103330c031000c000f000330cc31
noncomputable def c2242tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccd03c34cf0d30334030d300340c0d33034c30d
noncomputable def c2242tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c2242tll c2242tlr
noncomputable def c2242trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff2cc3cb3cf2ccfcb333233f373032cf0cb3f32
noncomputable def c2242trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33030cc3c330cccc00330f03830ce0f3383033
noncomputable def c2242tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2242trl c2242trr
noncomputable def c2242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c2242tl c2242tr
noncomputable def c2242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2242t⟩
theorem c2242tll_closed : every (GhostNGram.checkLocal c2242M c2242S 2) c2242tll.values = true := by
  decide +kernel
theorem c2242tlr_closed : every (GhostNGram.checkLocal c2242M c2242S 2) c2242tlr.values = true := by
  decide +kernel
theorem c2242tl_closed : every (GhostNGram.checkLocal c2242M c2242S 2) c2242tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c2242tll c2242tlr (by decide +kernel) c2242tll_closed c2242tlr_closed
theorem c2242trl_closed : every (GhostNGram.checkLocal c2242M c2242S 2) c2242trl.values = true := by
  decide +kernel
theorem c2242trr_closed : every (GhostNGram.checkLocal c2242M c2242S 2) c2242trr.values = true := by
  decide +kernel
theorem c2242tr_closed : every (GhostNGram.checkLocal c2242M c2242S 2) c2242tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2242trl c2242trr (by decide +kernel) c2242trl_closed c2242trr_closed
theorem c2242t_closed : every (GhostNGram.checkLocal c2242M c2242S 2) c2242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c2242tl c2242tr (by decide +kernel) c2242tl_closed c2242tr_closed
noncomputable def c2242 : VerifiedNonhalting4 := ⟨c2242M,
  GhostNGram.check_neverHalts c2242M c2242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2242t_closed)⟩
noncomputable def c2243M : Machine 4 := unpackMachine4 1033197277
noncomputable def c2243t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333cc0c8300e00c3800f1000c00ccc300c4c0cd
noncomputable def c2243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c2243t⟩
theorem c2243t_closed : every (GhostNGram.checkLocal c2243M c2243S 2) c2243t.values = true := by
  decide +kernel
noncomputable def c2243 : VerifiedNonhalting4 := ⟨c2243M,
  GhostNGram.check_neverHalts c2243M c2243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2243t_closed)⟩
noncomputable def c2244M : Machine 4 := unpackMachine4 1033197337
noncomputable def c2244tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f133cc400f1330c4cccc300c4c331303300cf0003303330000c00330cccc00ccc
noncomputable def c2244tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f37303233334c0cd03334c3cd30c34c00d33034c3f1333c403f133fc4cf0d
noncomputable def c2244tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2244tll c2244tlr
noncomputable def c2244trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3b3f0e0cc383c0ecf03b330e0c03b33f2cffcb30f2ccccb3f32cf3cb300e
noncomputable def c2244trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfccf3f330cccf3c3300ccf3333cc0cf3fce0c0cf3ccecc3383cceccf383c33
noncomputable def c2244tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c2244trl c2244trr
noncomputable def c2244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2244tl c2244tr
noncomputable def c2244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2244t⟩
theorem c2244tll_closed : every (GhostNGram.checkLocal c2244M c2244S 2) c2244tll.values = true := by
  decide +kernel
theorem c2244tlr_closed : every (GhostNGram.checkLocal c2244M c2244S 2) c2244tlr.values = true := by
  decide +kernel
theorem c2244tl_closed : every (GhostNGram.checkLocal c2244M c2244S 2) c2244tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2244tll c2244tlr (by decide +kernel) c2244tll_closed c2244tlr_closed
theorem c2244trl_closed : every (GhostNGram.checkLocal c2244M c2244S 2) c2244trl.values = true := by
  decide +kernel
theorem c2244trr_closed : every (GhostNGram.checkLocal c2244M c2244S 2) c2244trr.values = true := by
  decide +kernel
theorem c2244tr_closed : every (GhostNGram.checkLocal c2244M c2244S 2) c2244tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c2244trl c2244trr (by decide +kernel) c2244trl_closed c2244trr_closed
theorem c2244t_closed : every (GhostNGram.checkLocal c2244M c2244S 2) c2244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2244tl c2244tr (by decide +kernel) c2244tl_closed c2244tr_closed
noncomputable def c2244 : VerifiedNonhalting4 := ⟨c2244M,
  GhostNGram.check_neverHalts c2244M c2244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2244t_closed)⟩
noncomputable def c2245M : Machine 4 := unpackMachine4 1033197357
noncomputable def c2245tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf31330c4033130cc40ccc000c00cf000330c031
noncomputable def c2245tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cd30334cccd00f34c30d00fc4c00d33034cf0d
noncomputable def c2245tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2245tll c2245tlr
noncomputable def c2245trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f2cc3c83cf2cf3cb3f32cc0cb3c32cccc830f2
noncomputable def c2245trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f330f0cc333303ccc3cce0c0383c0e0c3383033
noncomputable def c2245tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c2245trl c2245trr
noncomputable def c2245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c2245tl c2245tr
noncomputable def c2245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2245t⟩
theorem c2245tll_closed : every (GhostNGram.checkLocal c2245M c2245S 2) c2245tll.values = true := by
  decide +kernel
theorem c2245tlr_closed : every (GhostNGram.checkLocal c2245M c2245S 2) c2245tlr.values = true := by
  decide +kernel
theorem c2245tl_closed : every (GhostNGram.checkLocal c2245M c2245S 2) c2245tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2245tll c2245tlr (by decide +kernel) c2245tll_closed c2245tlr_closed
theorem c2245trl_closed : every (GhostNGram.checkLocal c2245M c2245S 2) c2245trl.values = true := by
  decide +kernel
theorem c2245trr_closed : every (GhostNGram.checkLocal c2245M c2245S 2) c2245trr.values = true := by
  decide +kernel
theorem c2245tr_closed : every (GhostNGram.checkLocal c2245M c2245S 2) c2245tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c2245trl c2245trr (by decide +kernel) c2245trl_closed c2245trr_closed
theorem c2245t_closed : every (GhostNGram.checkLocal c2245M c2245S 2) c2245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c2245tl c2245tr (by decide +kernel) c2245tl_closed c2245tr_closed
noncomputable def c2245 : VerifiedNonhalting4 := ⟨c2245M,
  GhostNGram.check_neverHalts c2245M c2245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2245t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
