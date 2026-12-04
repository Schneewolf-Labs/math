import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part062
noncomputable def c1834M : Machine 4 := unpackMachine4 1100293587
noncomputable def c1834tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x178c000eb7e42f19400007b509719400007b50cf19400007b50000007ee2b7940000000000100000005bf71100000000000b7940178c00007b50
noncomputable def c1834tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x3adfb895000007ee222810000002de9281000008ade9281000bc000eb7e42e78c000eb7e49678c000eb7e4ce78c000eb7e40000000002281
noncomputable def c1834tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2897814435575780) c1834tlll c1834tllr
noncomputable def c1834tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x652593adfbcf1000053adfbcf1e32923adfbcf1000b93adfbcf19678c000f6cd10178c000f6cd1a4b8c000f6cd12e78c000f6cd1ce78c000f6cd1
noncomputable def c1834tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x9719400000a1ee329400000382000050000058a000055bf7158ace7393adfbcf1a4b393adfbcf12e7393adfbcf1967393adfbcf12f19400000382
noncomputable def c1834tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25534568316145) c1834tlrl c1834tlrr
noncomputable def c1834tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 807454862513) c1834tll c1834tlr
noncomputable def c1834trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xbc0000b63e9678c00007a2ece78c00007a2e0178c5bf71a2ea4b8c00007a2e000050016fe2600005dc56fe260178c00000a2e2e78c00007a2e
noncomputable def c1834trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x97199000075da000bc7ee2b63e2f1943adfb9462f199000075da9673c000eb63e0173c000eb63ea4b3c000eb63e2e73c000eb63ece73c000eb63e
noncomputable def c1834trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1779404951696958) c1834trll c1834trlr
noncomputable def c1834trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xce73901d6fe6ea4b3901d6fe6e2e73901d6fe6e9673901d6fe6e6525901d6fe6e01799000075dae329201d6fe6e000b901d6fe6e0173901d6fe6e
noncomputable def c1834trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x501d6fdf32e73c01d6fdb39673c01d6fdb3ce73c01d6fdb30173c01d6fdb300000dc56f483000bc01d6fdb36525c01d6fdb3a4b3c01d6fdb3
noncomputable def c1834trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1504387) c1834trrl c1834trrr
noncomputable def c1834tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3643339152848346) c1834trl c1834trr
noncomputable def c1834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3643317677984286) c1834tl c1834tr
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 5 0x3adfb5bf71dc56f01d6f0016f7ee2b000eb0000b0000700000), (unpackWindows 25 4 5 0xce73c9673c2e73ca4b3c0173c6525c000bcce739967392e739a4b390173965259000b9cf194971942f194e3292ce78c9678c2e78ca4b8c0178c0000500000), c1834t⟩
theorem c1834tlll_closed : every (GhostNGram.checkLocal c1834M c1834S 3) c1834tlll.values = true := by
  decide +kernel
theorem c1834tllr_closed : every (GhostNGram.checkLocal c1834M c1834S 3) c1834tllr.values = true := by
  decide +kernel
theorem c1834tll_closed : every (GhostNGram.checkLocal c1834M c1834S 3) c1834tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2897814435575780) c1834tlll c1834tllr (by decide +kernel) c1834tlll_closed c1834tllr_closed
theorem c1834tlrl_closed : every (GhostNGram.checkLocal c1834M c1834S 3) c1834tlrl.values = true := by
  decide +kernel
theorem c1834tlrr_closed : every (GhostNGram.checkLocal c1834M c1834S 3) c1834tlrr.values = true := by
  decide +kernel
theorem c1834tlr_closed : every (GhostNGram.checkLocal c1834M c1834S 3) c1834tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25534568316145) c1834tlrl c1834tlrr (by decide +kernel) c1834tlrl_closed c1834tlrr_closed
theorem c1834tl_closed : every (GhostNGram.checkLocal c1834M c1834S 3) c1834tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 807454862513) c1834tll c1834tlr (by decide +kernel) c1834tll_closed c1834tlr_closed
theorem c1834trll_closed : every (GhostNGram.checkLocal c1834M c1834S 3) c1834trll.values = true := by
  decide +kernel
theorem c1834trlr_closed : every (GhostNGram.checkLocal c1834M c1834S 3) c1834trlr.values = true := by
  decide +kernel
theorem c1834trl_closed : every (GhostNGram.checkLocal c1834M c1834S 3) c1834trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1779404951696958) c1834trll c1834trlr (by decide +kernel) c1834trll_closed c1834trlr_closed
theorem c1834trrl_closed : every (GhostNGram.checkLocal c1834M c1834S 3) c1834trrl.values = true := by
  decide +kernel
theorem c1834trrr_closed : every (GhostNGram.checkLocal c1834M c1834S 3) c1834trrr.values = true := by
  decide +kernel
theorem c1834trr_closed : every (GhostNGram.checkLocal c1834M c1834S 3) c1834trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1504387) c1834trrl c1834trrr (by decide +kernel) c1834trrl_closed c1834trrr_closed
theorem c1834tr_closed : every (GhostNGram.checkLocal c1834M c1834S 3) c1834tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3643339152848346) c1834trl c1834trr (by decide +kernel) c1834trl_closed c1834trr_closed
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 3) c1834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3643317677984286) c1834tl c1834tr (by decide +kernel) c1834tl_closed c1834tr_closed
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 1100301587
noncomputable def c1835tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff003fcc0ff000fc0000000c0c030300fc
noncomputable def c1835tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fc7c33103fc70331000c7003100cc4c331
noncomputable def c1835tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246780) c1835tlll c1835tllr
noncomputable def c1835tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3c800320c0c8fffd0fff73ffdffff4cffd03ff70ffd3ffc7cff10ffc73ff1fffc7cffd
noncomputable def c1835tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c1835tll c1835tlr
noncomputable def c1835trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f3bc0ce00f3b00ce0003b000e00338c0ce
noncomputable def c1835trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f380fcec3f38f3cef0f3833ceccf3bf3ce
noncomputable def c1835trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c1835trll c1835trlr
noncomputable def c1835trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcf3ff33ffcfcff3c3fcccff30ffcfc3f3c0fccc3f3fff383fcecff38ffce00fcc0ff3
noncomputable def c1835tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249806) c1835trl c1835trr
noncomputable def c1835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c1835tl c1835tr
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1835t⟩
theorem c1835tlll_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tlll.values = true := by
  decide +kernel
theorem c1835tllr_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tllr.values = true := by
  decide +kernel
theorem c1835tll_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246780) c1835tlll c1835tllr (by decide +kernel) c1835tlll_closed c1835tllr_closed
theorem c1835tlr_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tlr.values = true := by
  decide +kernel
theorem c1835tl_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c1835tll c1835tlr (by decide +kernel) c1835tll_closed c1835tlr_closed
theorem c1835trll_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835trll.values = true := by
  decide +kernel
theorem c1835trlr_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835trlr.values = true := by
  decide +kernel
theorem c1835trl_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c1835trll c1835trlr (by decide +kernel) c1835trll_closed c1835trlr_closed
theorem c1835trr_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835trr.values = true := by
  decide +kernel
theorem c1835tr_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249806) c1835trl c1835trr (by decide +kernel) c1835trl_closed c1835trr_closed
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c1835tl c1835tr (by decide +kernel) c1835tl_closed c1835tr_closed
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 1100309587
noncomputable def c1836tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x9678c000eb7e4ce78c000eb7e4a4b8c000eb7e4cf19400007b500178c000eb7e42e78c000eb7e40178c00007b502f19400007b50000000000b7940000000000100000007ee2710000000dc4eb7949719400007b50
noncomputable def c1836tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xce78c000f6cd1000053adfbcf1a4b8c000f6cd12e78c000f6cd19678c000f6cd1000003adfb895000bc000f6cb10000002de9281000000000228100000dc4e2281000003ade92810178c000f6cd1
noncomputable def c1836tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 807454816228) c1836tlll c1836tllr
noncomputable def c1836tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x50000058a000057ee2758a2f19400000382e329400000382000005bf713822e7393adfbcf1967393adfbcf1017393adfbcf1000b93adfbcf1a52593adfbcf1a4b393adfbcf1ce7393adfbcf1
noncomputable def c1836tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xa4b8c00007a2e2e78c00007a2e0000589d6fe260178c00000a2e0178c00007a2ecf1945bf71a1e000050016fe262f1945bf71a1e9719400000a1ecf19400000a1e971945bf71a1e0000501d6fe26
noncomputable def c1836tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 828567910877726) c1836tlrl c1836tlrr
noncomputable def c1836tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1779637866708209) c1836tll c1836tlr
noncomputable def c1836trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x2e73c000eb63e9673c000eb63e0173c000eb63e000bc000eb63ea525c000eb63ea4b3c000eb63e9678c7ee27a2ece78c7ee27a2ea4b8c7ee27a2ece78c00007a2e0178c7ee27a2e2e78c7ee27a2e000bc0000b63e
noncomputable def c1836trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xcf199000075da01799000075dae32943adfb9462f199000075da97199000075da2e73cdc4eb63e9673cdc4eb63e0173cdc4eb63e000bcdc4eb63ea525cdc4eb63ea4b3cdc4eb63ece73cdc4eb63e
noncomputable def c1836trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3631944605546046) c1836trll c1836trlr
noncomputable def c1836trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x173989d6fe6ea4b3989d6fe6e6529289d6fe6e000b989d6fe6ea525989d6fe6e2e73901d6fe6e9673901d6fe6e0173901d6fe6e000b901d6fe6ea525901d6fe6ea4b3901d6fe6ece73901d6fe6e
noncomputable def c1836trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xce73c01d6fdb30000501d6fdf3a4b3c01d6fdb32e73c01d6fdb39673c01d6fdb3000bc01d6fdb3a525c01d6fdb3000000016f4839673989d6fe6ece73989d6fe6e0000089d6f4830173c01d6fdb3
noncomputable def c1836trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 817184265141870) c1836trrl c1836trrr
noncomputable def c1836tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1779636909833838) c1836trl c1836trr
noncomputable def c1836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2647125783509550) c1836tl c1836tr
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 4 5 0x3adfb5bf7189d6f01d6f0016fdc4eb000eb0000b7ee270000700000), (unpackWindows 26 4 5 0xce73c9673c2e73ca4b3c0173ca525c000bcce739967392e739a4b3901739a5259000b9e3294cf194971942f19465292ce78c9678c2e78ca4b8c0178c0000500000), c1836t⟩
theorem c1836tlll_closed : every (GhostNGram.checkLocal c1836M c1836S 3) c1836tlll.values = true := by
  decide +kernel
theorem c1836tllr_closed : every (GhostNGram.checkLocal c1836M c1836S 3) c1836tllr.values = true := by
  decide +kernel
theorem c1836tll_closed : every (GhostNGram.checkLocal c1836M c1836S 3) c1836tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 807454816228) c1836tlll c1836tllr (by decide +kernel) c1836tlll_closed c1836tllr_closed
theorem c1836tlrl_closed : every (GhostNGram.checkLocal c1836M c1836S 3) c1836tlrl.values = true := by
  decide +kernel
theorem c1836tlrr_closed : every (GhostNGram.checkLocal c1836M c1836S 3) c1836tlrr.values = true := by
  decide +kernel
theorem c1836tlr_closed : every (GhostNGram.checkLocal c1836M c1836S 3) c1836tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 828567910877726) c1836tlrl c1836tlrr (by decide +kernel) c1836tlrl_closed c1836tlrr_closed
theorem c1836tl_closed : every (GhostNGram.checkLocal c1836M c1836S 3) c1836tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1779637866708209) c1836tll c1836tlr (by decide +kernel) c1836tll_closed c1836tlr_closed
theorem c1836trll_closed : every (GhostNGram.checkLocal c1836M c1836S 3) c1836trll.values = true := by
  decide +kernel
theorem c1836trlr_closed : every (GhostNGram.checkLocal c1836M c1836S 3) c1836trlr.values = true := by
  decide +kernel
theorem c1836trl_closed : every (GhostNGram.checkLocal c1836M c1836S 3) c1836trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3631944605546046) c1836trll c1836trlr (by decide +kernel) c1836trll_closed c1836trlr_closed
theorem c1836trrl_closed : every (GhostNGram.checkLocal c1836M c1836S 3) c1836trrl.values = true := by
  decide +kernel
theorem c1836trrr_closed : every (GhostNGram.checkLocal c1836M c1836S 3) c1836trrr.values = true := by
  decide +kernel
theorem c1836trr_closed : every (GhostNGram.checkLocal c1836M c1836S 3) c1836trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 817184265141870) c1836trrl c1836trrr (by decide +kernel) c1836trrl_closed c1836trrr_closed
theorem c1836tr_closed : every (GhostNGram.checkLocal c1836M c1836S 3) c1836tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1779636909833838) c1836trl c1836trr (by decide +kernel) c1836trl_closed c1836trr_closed
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 3) c1836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2647125783509550) c1836tl c1836tr (by decide +kernel) c1836tl_closed c1836tr_closed
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 1100317587
noncomputable def c1837tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x7ee29281000003adfb8950000000002281ce78c000eb7e4000bc000eb7e40000002de9281cf19400007b50e4b8c000eb7e40178c00007b500000000000100000000000b7949719400007b509678c000eb7e4
noncomputable def c1837tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x9719400000a1ecf19400000a1ee329400000382ce7393adfbcf12f19400000382000050000058a2f2593adfbcf1e4b393adfbcf1ce78c000f6cd1e4b8c000f6cd19678c000f6cd1017923adfbcf1967393adfbcf1
noncomputable def c1837tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 807454862513) c1837tll c1837tlr
noncomputable def c1837trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x97199000075dacf199000075dace73c000eb63ee4b3c000eb63e9673c000eb63e000bc3adfb946ce78c00007a2e000bc0000b63ee4b8c00007a2e000055bf71e260178c00000a2e9678c00007a2e2f25c000eb63e
noncomputable def c1837trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xce73c01d6fdb30000501d6fdf32f25c01d6fdb3e4b3c01d6fdb39673c01d6fdb3ce73901d6fe6e000000016f483e4b3901d6fe6e0179201d6fe6e2f25901d6fe6e9673901d6fe6e000005bf71483
noncomputable def c1837tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25945897465306) c1837trl c1837trr
noncomputable def c1837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 21476343334) c1837tl c1837tr
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0x3adfb5bf7101d6f0016f000eb0000b0000700000), (unpackWindows 18 4 5 0xce73c9673ce4b3c2f25c000bcce73996739e4b392f259cf1949719401792ce78c9678ce4b8c0178c0000500000), c1837t⟩
theorem c1837tll_closed : every (GhostNGram.checkLocal c1837M c1837S 3) c1837tll.values = true := by
  decide +kernel
theorem c1837tlr_closed : every (GhostNGram.checkLocal c1837M c1837S 3) c1837tlr.values = true := by
  decide +kernel
theorem c1837tl_closed : every (GhostNGram.checkLocal c1837M c1837S 3) c1837tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 807454862513) c1837tll c1837tlr (by decide +kernel) c1837tll_closed c1837tlr_closed
theorem c1837trl_closed : every (GhostNGram.checkLocal c1837M c1837S 3) c1837trl.values = true := by
  decide +kernel
theorem c1837trr_closed : every (GhostNGram.checkLocal c1837M c1837S 3) c1837trr.values = true := by
  decide +kernel
theorem c1837tr_closed : every (GhostNGram.checkLocal c1837M c1837S 3) c1837tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25945897465306) c1837trl c1837trr (by decide +kernel) c1837trl_closed c1837trr_closed
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 3) c1837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 21476343334) c1837tl c1837tr (by decide +kernel) c1837tl_closed c1837tr_closed
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 4943365587
noncomputable def c1838tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f1003c700f10c3c400310000000fcc03f30031
noncomputable def c1838tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc43ff1cffc4cff1fc3c40ff1c3fc7cff1
noncomputable def c1838tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c1838tll c1838tlr
noncomputable def c1838trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3ce0cf3b33ce3cf38f00e0c0cb000e0c03bf00e
noncomputable def c1838trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033fc3f33033f03f3300cfc03300fccc3f3
noncomputable def c1838tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c1838trl c1838trr
noncomputable def c1838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c1838tl c1838tr
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1838t⟩
theorem c1838tll_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tll.values = true := by
  decide +kernel
theorem c1838tlr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tlr.values = true := by
  decide +kernel
theorem c1838tl_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c1838tll c1838tlr (by decide +kernel) c1838tll_closed c1838tlr_closed
theorem c1838trl_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838trl.values = true := by
  decide +kernel
theorem c1838trr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838trr.values = true := by
  decide +kernel
theorem c1838tr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c1838trl c1838trr (by decide +kernel) c1838trl_closed c1838trr_closed
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c1838tl c1838tr (by decide +kernel) c1838tl_closed c1838tr_closed
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 10063365587
noncomputable def c1839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f130c8c310cc4f310ff0ffc00000fc33f0031
noncomputable def c1839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3c3f3c03f0cfffc8cce33cbcf23fc8fce
noncomputable def c1839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1839tl c1839tr
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1839t⟩
theorem c1839tl_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tl.values = true := by
  decide +kernel
theorem c1839tr_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tr.values = true := by
  decide +kernel
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1839tl c1839tr (by decide +kernel) c1839tl_closed c1839tr_closed
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 11343365587
noncomputable def c1840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00f3f383f3cc3cc323cc803100000fc0fc4cce
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1840t⟩
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840t.values = true := by
  decide +kernel
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 15183365587
noncomputable def c1841t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff0c0c833ce00fcc003100003303c003f00ff1
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1841t⟩
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841t.values = true := by
  decide +kernel
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 17743365587
noncomputable def c1842tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc4f0f1fc3c430f10000000fc000c730f1
noncomputable def c1842tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303ffc03300fcc33cecc038f00efc038c033
noncomputable def c1842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1842tl c1842tr
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c1842t⟩
theorem c1842tl_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tl.values = true := by
  decide +kernel
theorem c1842tr_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tr.values = true := by
  decide +kernel
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1842tl c1842tr (by decide +kernel) c1842tl_closed c1842tr_closed
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 24143365587
noncomputable def c1843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff0fcccce3f3b03f33c83f130c83fc00000fc00c4ff2
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1843t⟩
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 1) c1843t.values = true := by
  decide +kernel
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 8805765587
noncomputable def c1844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc7cfcfff3f3c0003c3c0cf00fc
noncomputable def c1844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3f3333cffe30c8f3233f80f3
noncomputable def c1844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1844tl c1844tr
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1844t⟩
theorem c1844tl_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tl.values = true := by
  decide +kernel
theorem c1844tr_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tr.values = true := by
  decide +kernel
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1844tl c1844tr (by decide +kernel) c1844tl_closed c1844tr_closed
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 15205765587
noncomputable def c1845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffcffe30c8cfe0fcfffc00c40fc0003c3cf3f03f1
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1845t⟩
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845t.values = true := by
  decide +kernel
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 21605765587
noncomputable def c1846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff3ff8c3233f83f300c43fcfff00fc0003c3cf3f03f1
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1846t⟩
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846t.values = true := by
  decide +kernel
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 24165765587
noncomputable def c1847tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc43fc3ff3ffc03f0cfc00003c0f0f3cfc
noncomputable def c1847tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffcffe0fcccff3fc8cfe30c8cf20fc83fe
noncomputable def c1847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1847tl c1847tr
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1847t⟩
theorem c1847tl_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847tl.values = true := by
  decide +kernel
theorem c1847tr_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847tr.values = true := by
  decide +kernel
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 1) c1847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1847tl c1847tr (by decide +kernel) c1847tl_closed c1847tr_closed
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 25445765587
noncomputable def c1848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcfff0fcccfe3ff8cff0fc7ffc00c40fc0003c3cf3f0c32
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1848t⟩
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 1) c1848t.values = true := by
  decide +kernel
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 1128973587
noncomputable def c1849tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc4f0cdf3ff00ffc33ff0003130ff3c0fc00ff000fc00003c03c303f3c3fc
noncomputable def c1849tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffccfff33cfcc03f30cfcc0ff30fff830320cff83fcd3cf340fcd3ff34f0f3
noncomputable def c1849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1849tl c1849tr
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1849t⟩
theorem c1849tl_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849tl.values = true := by
  decide +kernel
theorem c1849tr_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849tr.values = true := by
  decide +kernel
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 2) c1849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1849tl c1849tr (by decide +kernel) c1849tl_closed c1849tr_closed
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 1128981587
noncomputable def c1850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cdc037ff10037c0dcfc70310fc70fc00000fc00c4ff1
noncomputable def c1850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f33ffbffecfccc3233f8fcd0f373cdff37cfe
noncomputable def c1850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1850tl c1850tr
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1850t⟩
theorem c1850tl_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tl.values = true := by
  decide +kernel
theorem c1850tr_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tr.values = true := by
  decide +kernel
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1850tl c1850tr (by decide +kernel) c1850tl_closed c1850tr_closed
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 1129021587
noncomputable def c1851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcccfe3ff8c32f337fcd3cc8f0d3037c0d0fc400003f00310037f0d
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1851t⟩
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851t.values = true := by
  decide +kernel
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 1129101587
noncomputable def c1852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f330c8ffdfff4cfef3f7c3d33f403100000fc0fc43fd
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1852t⟩
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 1) c1852t.values = true := by
  decide +kernel
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 1129109587
noncomputable def c1853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0fcfffd30c8cfe0fc7c3d00000fc00c7cfd
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1853t⟩
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853t.values = true := by
  decide +kernel
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 4972165587
noncomputable def c1854tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff1c3fc7f0fc000c700310c3f330fc0000000fcc03f0f0fc
noncomputable def c1854tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0f8f032fc0c8303e3ffc7fff1f3fc43ff1cffc43032
noncomputable def c1854tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c1854tll c1854tlr
noncomputable def c1854trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3fe00fcc33feccff8f3fef03f8f0fe003fb00fe303fbf0fe
noncomputable def c1854trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3c33cfccf3cf3cfc0f3cc3cf30fcfc3f300f3fc3cf
noncomputable def c1854tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197619) c1854trl c1854trr
noncomputable def c1854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c1854tl c1854tr
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1854t⟩
theorem c1854tll_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tll.values = true := by
  decide +kernel
theorem c1854tlr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tlr.values = true := by
  decide +kernel
theorem c1854tl_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c1854tll c1854tlr (by decide +kernel) c1854tll_closed c1854tlr_closed
theorem c1854trl_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trl.values = true := by
  decide +kernel
theorem c1854trr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854trr.values = true := by
  decide +kernel
theorem c1854tr_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197619) c1854trl c1854trr (by decide +kernel) c1854trl_closed c1854trr_closed
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 2) c1854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c1854tl c1854tr (by decide +kernel) c1854tl_closed c1854tr_closed
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 6252165587
noncomputable def c1855tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c40ff1000c70031003c730fc3c3f300fc0000000fc0c3f3f0fc
noncomputable def c1855tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303efc0f830323c0cbf032cffc4fff133fc7cff10ffc7fff1
noncomputable def c1855tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200689) c1855tll c1855tlr
noncomputable def c1855trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f000fc0fccc3f3f0fcff3fe000cf33fefc3f833fe3cff803f3
noncomputable def c1855trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cffcf3fc3cf0cf3f33cf00f3f03cfc033cc0cff033cc3cf
noncomputable def c1855tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 207) c1855trl c1855trr
noncomputable def c1855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c1855tl c1855tr
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1855t⟩
theorem c1855tll_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tll.values = true := by
  decide +kernel
theorem c1855tlr_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tlr.values = true := by
  decide +kernel
theorem c1855tl_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200689) c1855tll c1855tlr (by decide +kernel) c1855tll_closed c1855tlr_closed
theorem c1855trl_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855trl.values = true := by
  decide +kernel
theorem c1855trr_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855trr.values = true := by
  decide +kernel
theorem c1855tr_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 207) c1855trl c1855trr (by decide +kernel) c1855trl_closed c1855trr_closed
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 2) c1855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c1855tl c1855tr (by decide +kernel) c1855tl_closed c1855tr_closed
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 8812165587
noncomputable def c1856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccbc323cc83f1fff003130cbcfc03f0cfc3cf00000c0033cfcf0ffc
noncomputable def c1856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333c3f3033fccffffbcfe3ffbf3effcbc3e33f80f3
noncomputable def c1856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1856tl c1856tr
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1856t⟩
theorem c1856tl_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tl.values = true := by
  decide +kernel
theorem c1856tr_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tr.values = true := by
  decide +kernel
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1856tl c1856tr (by decide +kernel) c1856tl_closed c1856tr_closed
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 11372165587
noncomputable def c1857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc83323cc8c320cc43f1f0cbffc0ff0ffc33f000003000fcf3f0031
noncomputable def c1857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcffffbcfe3ff83f3fcf833e3cfbff2f3c8ff2f0f8cfe
noncomputable def c1857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1857tl c1857tr
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1857t⟩
theorem c1857tl_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tl.values = true := by
  decide +kernel
theorem c1857tr_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857tr.values = true := by
  decide +kernel
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 1) c1857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1857tl c1857tr (by decide +kernel) c1857tl_closed c1857tr_closed
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 12652165587
noncomputable def c1858tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ffc00c7cfc00000fc33f0ffc
noncomputable def c1858tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbff230fbf3230cbc323ccbcf2
noncomputable def c1858tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1858tll c1858tlr
noncomputable def c1858trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0330cccffefcf8cfef3fbffe
noncomputable def c1858trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cf0f303fc0f0c3ff0f
noncomputable def c1858tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1858trl c1858trr
noncomputable def c1858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1858tl c1858tr
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1858t⟩
theorem c1858tll_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tll.values = true := by
  decide +kernel
theorem c1858tlr_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tlr.values = true := by
  decide +kernel
theorem c1858tl_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1858tll c1858tlr (by decide +kernel) c1858tll_closed c1858tlr_closed
theorem c1858trl_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858trl.values = true := by
  decide +kernel
theorem c1858trr_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858trr.values = true := by
  decide +kernel
theorem c1858tr_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1858trl c1858trr (by decide +kernel) c1858trl_closed c1858trr_closed
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1858tl c1858tr (by decide +kernel) c1858tl_closed c1858tr_closed
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 15212165587
noncomputable def c1859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32fff00310fc7cfc00000fc33f0ffc
noncomputable def c1859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3ffcffef0f8cfef3fbffe
noncomputable def c1859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1859tl c1859tr
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1859t⟩
theorem c1859tl_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859tl.values = true := by
  decide +kernel
theorem c1859tr_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859tr.values = true := by
  decide +kernel
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1859tl c1859tr (by decide +kernel) c1859tl_closed c1859tr_closed
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 17772165587
noncomputable def c1860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c83f130cbcfc00000fc33f0031
noncomputable def c1860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffffe33fbcfe3ff83f3
noncomputable def c1860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1860tl c1860tr
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1860t⟩
theorem c1860tl_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tl.values = true := by
  decide +kernel
theorem c1860tr_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tr.values = true := by
  decide +kernel
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1860tl c1860tr (by decide +kernel) c1860tl_closed c1860tr_closed
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 21612165587
noncomputable def c1861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4c32fff00310cc7cfc0ff00fc00003c033f0ffc
noncomputable def c1861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffffe0fcc3ff33fbcfe33c8ff2f0f8ffe
noncomputable def c1861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1861tl c1861tr
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1861t⟩
theorem c1861tl_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tl.values = true := by
  decide +kernel
theorem c1861tr_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tr.values = true := by
  decide +kernel
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1861tl c1861tr (by decide +kernel) c1861tl_closed c1861tr_closed
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 24172165587
noncomputable def c1862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8cf20cc43f130cbcfc0ff00fc00003c033f0031
noncomputable def c1862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffffe0fcc3fff3f83fe3fcbc3e33f8ffe
noncomputable def c1862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1862tl c1862tr
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1862t⟩
theorem c1862tl_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tl.values = true := by
  decide +kernel
theorem c1862tr_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862tr.values = true := by
  decide +kernel
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 1) c1862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1862tl c1862tr (by decide +kernel) c1862tl_closed c1862tr_closed
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
noncomputable def c1863M : Machine 4 := unpackMachine4 25452165587
noncomputable def c1863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c83f130cbcfc00000fc33f0031
noncomputable def c1863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffffe33fbcfe3ff83f3
noncomputable def c1863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1863tl c1863tr
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1863t⟩
theorem c1863tl_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863tl.values = true := by
  decide +kernel
theorem c1863tr_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863tr.values = true := by
  decide +kernel
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1863tl c1863tr (by decide +kernel) c1863tl_closed c1863tr_closed
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 8815365587
noncomputable def c1864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c80310fc4f3c000030030f00fc
noncomputable def c1864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c0cff33fc0f33f8ffe0fcff0f
noncomputable def c1864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1864tl c1864tr
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1864t⟩
theorem c1864tl_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tl.values = true := by
  decide +kernel
theorem c1864tr_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tr.values = true := by
  decide +kernel
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1864tl c1864tr (by decide +kernel) c1864tl_closed c1864tr_closed
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 15215365587
noncomputable def c1865t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0ff0c0c833fe00fcc003100003f03c003f00ff1
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1865t⟩
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 2) c1865t.values = true := by
  decide +kernel
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 21615365587
noncomputable def c1866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff00310cc4cfc00003c003f03fc
noncomputable def c1866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0ffcff0ffcffe33c8ff233f83f3
noncomputable def c1866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1866tl c1866tr
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1866t⟩
theorem c1866tl_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866tl.values = true := by
  decide +kernel
theorem c1866tr_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866tr.values = true := by
  decide +kernel
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 1) c1866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1866tl c1866tr (by decide +kernel) c1866tl_closed c1866tr_closed
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 24175365587
noncomputable def c1867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcffe0fcfc3f0fc4c3200000fc00c4cfe
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1867t⟩
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 1) c1867t.values = true := by
  decide +kernel
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 25455365587
noncomputable def c1868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff3ff8c3233f803100000fc0fc43f3
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1868t⟩
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868t.values = true := by
  decide +kernel
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part062
