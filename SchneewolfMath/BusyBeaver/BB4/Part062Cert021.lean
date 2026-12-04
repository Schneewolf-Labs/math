import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part062
noncomputable def c1827M : Machine 4 := unpackMachine4 1100181587
noncomputable def c1827tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3fc00ff303fc30ff000fc0000000c0c030300fc
noncomputable def c1827tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff103fc70ff133fc4c331c00c40331c0cc7c331
noncomputable def c1827tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1827tlll c1827tllr
noncomputable def c1827tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3cdc033403cdc0f34000dcffc4fff1fffc400cd
noncomputable def c1827tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff373fcd3ff37cfcd03f370fcd33f343fcd
noncomputable def c1827tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c1827tlrl c1827tlrr
noncomputable def c1827tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c1827tll c1827tlr
noncomputable def c1827trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0ce0033b00ce30338000e0c0c830f2cc3cb000e
noncomputable def c1827trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f38f3cefcf3833cec0f38c3cef0f3b33ce
noncomputable def c1827trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c1827trll c1827trlr
noncomputable def c1827trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f3fff3803f3c0fcf3fce33f3bcfce0ff38ffce
noncomputable def c1827trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcf3ff33ffcfcff303fcf0ff333fcc3ff3
noncomputable def c1827trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246771) c1827trrl c1827trrr
noncomputable def c1827tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200654) c1827trl c1827trr
noncomputable def c1827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1827tl c1827tr
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1827t⟩
theorem c1827tlll_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tlll.values = true := by
  decide +kernel
theorem c1827tllr_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tllr.values = true := by
  decide +kernel
theorem c1827tll_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1827tlll c1827tllr (by decide +kernel) c1827tlll_closed c1827tllr_closed
theorem c1827tlrl_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tlrl.values = true := by
  decide +kernel
theorem c1827tlrr_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tlrr.values = true := by
  decide +kernel
theorem c1827tlr_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c1827tlrl c1827tlrr (by decide +kernel) c1827tlrl_closed c1827tlrr_closed
theorem c1827tl_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c1827tll c1827tlr (by decide +kernel) c1827tll_closed c1827tlr_closed
theorem c1827trll_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827trll.values = true := by
  decide +kernel
theorem c1827trlr_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827trlr.values = true := by
  decide +kernel
theorem c1827trl_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c1827trll c1827trlr (by decide +kernel) c1827trll_closed c1827trlr_closed
theorem c1827trrl_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827trrl.values = true := by
  decide +kernel
theorem c1827trrr_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827trrr.values = true := by
  decide +kernel
theorem c1827trr_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246771) c1827trrl c1827trrr (by decide +kernel) c1827trrl_closed c1827trrr_closed
theorem c1827tr_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200654) c1827trl c1827trr (by decide +kernel) c1827trl_closed c1827trr_closed
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1827tl c1827tr (by decide +kernel) c1827tl_closed c1827tr_closed
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 1100189587
noncomputable def c1828tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff003fcc0ff000fc0000000c0c030300fc
noncomputable def c1828tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fc7c33103fc70331000c7003100cc4c331
noncomputable def c1828tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246780) c1828tlll c1828tllr
noncomputable def c1828tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3c800320c0c8ffcd0ff373fcdfff34cfcd03f370fcd3ffc7cff10ffc73ff1fffc7cfcd
noncomputable def c1828tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c1828tll c1828tlr
noncomputable def c1828trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f3bc0ce00f3b00ce0003b000e00338c0ce
noncomputable def c1828trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f380fcec3f38f3cef0f3833ceccf3bf3ce
noncomputable def c1828trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c1828trll c1828trlr
noncomputable def c1828trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcf3ff33ffcfcff3c3fcccff30ffcfc3f3c0fccc3f3fff383fcecff38ffce00fcc0ff3
noncomputable def c1828tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249806) c1828trl c1828trr
noncomputable def c1828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c1828tl c1828tr
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1828t⟩
theorem c1828tlll_closed : every (GhostNGram.checkLocal c1828M c1828S 2) c1828tlll.values = true := by
  decide +kernel
theorem c1828tllr_closed : every (GhostNGram.checkLocal c1828M c1828S 2) c1828tllr.values = true := by
  decide +kernel
theorem c1828tll_closed : every (GhostNGram.checkLocal c1828M c1828S 2) c1828tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246780) c1828tlll c1828tllr (by decide +kernel) c1828tlll_closed c1828tllr_closed
theorem c1828tlr_closed : every (GhostNGram.checkLocal c1828M c1828S 2) c1828tlr.values = true := by
  decide +kernel
theorem c1828tl_closed : every (GhostNGram.checkLocal c1828M c1828S 2) c1828tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c1828tll c1828tlr (by decide +kernel) c1828tll_closed c1828tlr_closed
theorem c1828trll_closed : every (GhostNGram.checkLocal c1828M c1828S 2) c1828trll.values = true := by
  decide +kernel
theorem c1828trlr_closed : every (GhostNGram.checkLocal c1828M c1828S 2) c1828trlr.values = true := by
  decide +kernel
theorem c1828trl_closed : every (GhostNGram.checkLocal c1828M c1828S 2) c1828trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c1828trll c1828trlr (by decide +kernel) c1828trll_closed c1828trlr_closed
theorem c1828trr_closed : every (GhostNGram.checkLocal c1828M c1828S 2) c1828trr.values = true := by
  decide +kernel
theorem c1828tr_closed : every (GhostNGram.checkLocal c1828M c1828S 2) c1828tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249806) c1828trl c1828trr (by decide +kernel) c1828trl_closed c1828trr_closed
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 2) c1828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c1828tl c1828tr (by decide +kernel) c1828tl_closed c1828tr_closed
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 1100213587
noncomputable def c1829tl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xbc7ee76cb1000009adfb815000bc000f6cb10000082de9281000007ee022810000002de9281000003adfb815000bc7ee6b7e40178c5bf73b50000bc000eb7e4000007ee0b7940000000000100000005bf70100000000000b7940178c00007b500000000002281
noncomputable def c1829tr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x5dcd6fdf300000dc16f4830000501d6fdf3017995bf735da2f1949adfb9c201799000075da000000016f483000bc7ee0b63e0178c5bf70a2e000bc0000b63e00005dc16fe26000050000058a000055bf7058a000050016fe260178c00000a2e2f1943adfb9c2
noncomputable def c1829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 828567910876034) c1829tl c1829tr
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 4 5 0x9adfb3adfb5bf735bf70dcd6fdc16f01d6f0016f7ee6b7ee0b000eb0000b0000700000), (unpackWindows 4 4 5 0xbc0178c0000500000), c1829t⟩
theorem c1829tl_closed : every (GhostNGram.checkLocal c1829M c1829S 3) c1829tl.values = true := by
  decide +kernel
theorem c1829tr_closed : every (GhostNGram.checkLocal c1829M c1829S 3) c1829tr.values = true := by
  decide +kernel
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 3) c1829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 828567910876034) c1829tl c1829tr (by decide +kernel) c1829tl_closed c1829tr_closed
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 1100221587
noncomputable def c1830tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x6538c000eb7e4a719400007b50cf19400007b500178c000eb7e40178c00007b500000000000100000000000b794000005bf737942f19400007b50
noncomputable def c1830tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xbc000f6cb100000dcde9281000005bf70281000003adfb8150000000002281a678c000eb7e4ce78c000eb7e4000bc000eb7e40000002de9281
noncomputable def c1830tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 817538435823588) c1830tlll c1830tllr
noncomputable def c1830tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xb93adfbcf12f1943adfbcf1a71943adfbcf1cf1943adfbcf1ce78c000f6cd16538c000f6cd12e78c000f6cd1a678c000f6cd1000053adfbcf1
noncomputable def c1830tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xa719400000a1e2f19400000382e329400000382000050000058aa67393adfbcf1017393adfbcf1653393adfbcf12e7393adfbcf1ce7393adfbcf1
noncomputable def c1830tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3996283373075697) c1830tlrl c1830tlrr
noncomputable def c1830tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25890063871185) c1830tll c1830tlr
noncomputable def c1830trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xe329c000eb63ea678c00007a2ece78c00007a2e000bc0000b63e6538c00007a2e000050016fe26000057ee6fe260178c00000a2e2e78c00007a2e
noncomputable def c1830trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xa7199000075da000053adfb9c20178c3adfba4e2f199000075dace73c000eb63e6533c000eb63e2e73c000eb63ea673c000eb63e000bc5bf7363e
noncomputable def c1830trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25546466440766) c1830trll c1830trlr
noncomputable def c1830trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xce73901d6fe6e6533901d6fe6e2e73901d6fe6ea673901d6fe6ee329901d6fe6e01799000075da2f19401d6fe6e000b901d6fe6e0173901d6fe6e
noncomputable def c1830trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x501d6fdf32e73c01d6fdb3a673c01d6fdb3ce73c01d6fdb30173c01d6fdb3000007ee6f483000bc01d6fdb3e329c01d6fdb36533c01d6fdb3
noncomputable def c1830trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1504387) c1830trrl c1830trrr
noncomputable def c1830tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3643339152848346) c1830trl c1830trr
noncomputable def c1830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3643317677984286) c1830tl c1830tr
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 5 0x3adfb5bf737ee6f01d6f0016f000eb0000b0000700000), (unpackWindows 24 4 5 0xce73ca673c2e73c6533c0173ce329c000bcce739a67392e7396533901739e3299000b9cf194a71942f194ce78ca678c2e78c6538c0178c0000500000), c1830t⟩
theorem c1830tlll_closed : every (GhostNGram.checkLocal c1830M c1830S 3) c1830tlll.values = true := by
  decide +kernel
theorem c1830tllr_closed : every (GhostNGram.checkLocal c1830M c1830S 3) c1830tllr.values = true := by
  decide +kernel
theorem c1830tll_closed : every (GhostNGram.checkLocal c1830M c1830S 3) c1830tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 817538435823588) c1830tlll c1830tllr (by decide +kernel) c1830tlll_closed c1830tllr_closed
theorem c1830tlrl_closed : every (GhostNGram.checkLocal c1830M c1830S 3) c1830tlrl.values = true := by
  decide +kernel
theorem c1830tlrr_closed : every (GhostNGram.checkLocal c1830M c1830S 3) c1830tlrr.values = true := by
  decide +kernel
theorem c1830tlr_closed : every (GhostNGram.checkLocal c1830M c1830S 3) c1830tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3996283373075697) c1830tlrl c1830tlrr (by decide +kernel) c1830tlrl_closed c1830tlrr_closed
theorem c1830tl_closed : every (GhostNGram.checkLocal c1830M c1830S 3) c1830tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25890063871185) c1830tll c1830tlr (by decide +kernel) c1830tll_closed c1830tlr_closed
theorem c1830trll_closed : every (GhostNGram.checkLocal c1830M c1830S 3) c1830trll.values = true := by
  decide +kernel
theorem c1830trlr_closed : every (GhostNGram.checkLocal c1830M c1830S 3) c1830trlr.values = true := by
  decide +kernel
theorem c1830trl_closed : every (GhostNGram.checkLocal c1830M c1830S 3) c1830trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25546466440766) c1830trll c1830trlr (by decide +kernel) c1830trll_closed c1830trlr_closed
theorem c1830trrl_closed : every (GhostNGram.checkLocal c1830M c1830S 3) c1830trrl.values = true := by
  decide +kernel
theorem c1830trrr_closed : every (GhostNGram.checkLocal c1830M c1830S 3) c1830trrr.values = true := by
  decide +kernel
theorem c1830trr_closed : every (GhostNGram.checkLocal c1830M c1830S 3) c1830trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1504387) c1830trrl c1830trrr (by decide +kernel) c1830trrl_closed c1830trrr_closed
theorem c1830tr_closed : every (GhostNGram.checkLocal c1830M c1830S 3) c1830tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3643339152848346) c1830trl c1830trr (by decide +kernel) c1830trl_closed c1830trr_closed
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 3) c1830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3643317677984286) c1830tl c1830tr (by decide +kernel) c1830tl_closed c1830tr_closed
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 1100229587
noncomputable def c1831tllll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x2f1945bf73b502f19400007b50a719400007b50cf19400007b5000000dc0eb7940000000000100000007ee07100000000000b7940178c00007b50
noncomputable def c1831tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xa538c7ee6b7e4ce78c000eb7e4000bc000eb7e40178c7ee6b7e42e78c000eb7e4cf1945bf73b500178c000eb7e4a538c000eb7e4a678c000eb7e4
noncomputable def c1831tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2939631779134288) c1831tllll c1831tlllr
noncomputable def c1831tllrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x178c000f6cd1000003ade9281000003adfb815000bc000f6cb100000dc0e2281a678c7ee6b7e4ce78c7ee6b7e400000000022810000002de9281
noncomputable def c1831tllrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xce78c7ee76cd12e78c7ee76cd1a678c7ee76cd10178c7ee76cd12e78c000f6cd1a678c000f6cd1ce78c000f6cd1a538c7ee76cd1
noncomputable def c1831tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2906610528644305) c1831tllrl c1831tllrr
noncomputable def c1831tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 817540563908580) c1831tlll c1831tllr
noncomputable def c1831tlrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x59adfbcf12e7393adfbcf1a67393adfbcf1ce7393adfbcf1017393adfbcf1e32943adfbcf1000b93adfbcf1652993adfbcf1a53393adfbcf1
noncomputable def c1831tlrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x2f19400000382a67399adfbcf1ce7399adfbcf1a53399adfbcf1000b99adfbcf1652999adfbcf1017399adfbcf12e7399adfbcf1
noncomputable def c1831tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3996263508851953) c1831tlrll c1831tlrlr
noncomputable def c1831tlrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xcf1945bf70a1ecf19400000a1e2f1945bf70a1ea71945bf70a1e2f19400000a1e000005bf70382000050000058a000057ee0758aa719400000a1e
noncomputable def c1831tlrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xce78c00007a2e2e78c00007a2ea678c00007a2e0178c00007a2e0000501d6fe260000581d6fe260178c00000a2ea538c00007a2e
noncomputable def c1831tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 21476343334) c1831tlrrl c1831tlrrr
noncomputable def c1831tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3996260910498690) c1831tlrl c1831tlrr
noncomputable def c1831tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 22462577905) c1831tll c1831tlr
noncomputable def c1831trlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xbc000eb63ea678c5bf73a2ece78c5bf73a2e000bc0000b63ece78c7ee07a2ea538c7ee07a2e2e78c7ee07a2ea678c7ee07a2e2e78c5bf73a2e
noncomputable def c1831trllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xa533cdc0eb63e000bcdc0eb63e6529cdc0eb63e0173cdc0eb63ea673c000eb63e0173c000eb63ea533c000eb63e2e73c000eb63ece73c000eb63e
noncomputable def c1831trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1779679829603902) c1831trlll c1831trllr
noncomputable def c1831trlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xcf1943adfba4ea673c7ee6b63ece73c7ee6b63ee32943adfb9c2a533c7ee6b63ea673cdc0eb63ece73cdc0eb63e0173c7ee6b63e2e73c7ee6b63e
noncomputable def c1831trlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xb901d6fe6ecf1995bf735dae329401d6fe6e2f1995bf735daa7199000075dacf199000075da01799000075daa71995bf735da
noncomputable def c1831trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 828589385741786) c1831trlrl c1831trlrr
noncomputable def c1831trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 817198529427006) c1831trll c1831trlr
noncomputable def c1831trrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x173981d6fe6ee329481d6fe6e000b981d6fe6e6529981d6fe6ea673901d6fe6e0173901d6fe6ea533901d6fe6e2e73901d6fe6ece73901d6fe6e
noncomputable def c1831trrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x2e739dcd6fe6e01739dcd6fe6ea5339dcd6fe6e000b9dcd6fe6e2e73981d6fe6ea673981d6fe6ece73981d6fe6e65299dcd6fe6e
noncomputable def c1831trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2906256223698542) c1831trrll c1831trrlr
noncomputable def c1831trrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xa673c01d6fdb30173c01d6fdb3a533c01d6fdb32e73c01d6fdb3000bc01d6fdb3ce739dcd6fe6e000000016f4830000081d6f4836529c01d6fdb3
noncomputable def c1831trrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x501d6fdf3a673cdcd6fdb3ce73cdcd6fdb3a533cdcd6fdb3000bcdcd6fdb36529cdcd6fdb30173cdcd6fdb32e73cdcd6fdb3
noncomputable def c1831trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3631944635448755) c1831trrrl c1831trrrr
noncomputable def c1831trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2928247982980718) c1831trrl c1831trrr
noncomputable def c1831tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1779666974604910) c1831trl c1831trr
noncomputable def c1831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25892191500846) c1831tl c1831tr
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 4 5 0x3adfb5bf735bf70dcd6f81d6f01d6f0016f7ee6bdc0eb000eb0000b7ee070000700000), (unpackWindows 25 4 5 0xce73ca673c2e73ca533c0173c6529c000bcce739a67392e739a53390173965299000b9e3294cf194a71942f194ce78ca678c2e78ca538c0178c0000500000), c1831t⟩
theorem c1831tllll_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831tllll.values = true := by
  decide +kernel
theorem c1831tlllr_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831tlllr.values = true := by
  decide +kernel
theorem c1831tlll_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2939631779134288) c1831tllll c1831tlllr (by decide +kernel) c1831tllll_closed c1831tlllr_closed
theorem c1831tllrl_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831tllrl.values = true := by
  decide +kernel
theorem c1831tllrr_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831tllrr.values = true := by
  decide +kernel
theorem c1831tllr_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2906610528644305) c1831tllrl c1831tllrr (by decide +kernel) c1831tllrl_closed c1831tllrr_closed
theorem c1831tll_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 817540563908580) c1831tlll c1831tllr (by decide +kernel) c1831tlll_closed c1831tllr_closed
theorem c1831tlrll_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831tlrll.values = true := by
  decide +kernel
theorem c1831tlrlr_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831tlrlr.values = true := by
  decide +kernel
theorem c1831tlrl_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3996263508851953) c1831tlrll c1831tlrlr (by decide +kernel) c1831tlrll_closed c1831tlrlr_closed
theorem c1831tlrrl_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831tlrrl.values = true := by
  decide +kernel
theorem c1831tlrrr_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831tlrrr.values = true := by
  decide +kernel
theorem c1831tlrr_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 21476343334) c1831tlrrl c1831tlrrr (by decide +kernel) c1831tlrrl_closed c1831tlrrr_closed
theorem c1831tlr_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3996260910498690) c1831tlrl c1831tlrr (by decide +kernel) c1831tlrl_closed c1831tlrr_closed
theorem c1831tl_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 22462577905) c1831tll c1831tlr (by decide +kernel) c1831tll_closed c1831tlr_closed
theorem c1831trlll_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831trlll.values = true := by
  decide +kernel
theorem c1831trllr_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831trllr.values = true := by
  decide +kernel
theorem c1831trll_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1779679829603902) c1831trlll c1831trllr (by decide +kernel) c1831trlll_closed c1831trllr_closed
theorem c1831trlrl_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831trlrl.values = true := by
  decide +kernel
theorem c1831trlrr_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831trlrr.values = true := by
  decide +kernel
theorem c1831trlr_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 828589385741786) c1831trlrl c1831trlrr (by decide +kernel) c1831trlrl_closed c1831trlrr_closed
theorem c1831trl_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 817198529427006) c1831trll c1831trlr (by decide +kernel) c1831trll_closed c1831trlr_closed
theorem c1831trrll_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831trrll.values = true := by
  decide +kernel
theorem c1831trrlr_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831trrlr.values = true := by
  decide +kernel
theorem c1831trrl_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2906256223698542) c1831trrll c1831trrlr (by decide +kernel) c1831trrll_closed c1831trrlr_closed
theorem c1831trrrl_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831trrrl.values = true := by
  decide +kernel
theorem c1831trrrr_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831trrrr.values = true := by
  decide +kernel
theorem c1831trrr_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3631944635448755) c1831trrrl c1831trrrr (by decide +kernel) c1831trrrl_closed c1831trrrr_closed
theorem c1831trr_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2928247982980718) c1831trrl c1831trrr (by decide +kernel) c1831trrl_closed c1831trrr_closed
theorem c1831tr_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1779666974604910) c1831trl c1831trr (by decide +kernel) c1831trl_closed c1831trr_closed
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25892191500846) c1831tl c1831tr (by decide +kernel) c1831tl_closed c1831tr_closed
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 1100237587
noncomputable def c1832tl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x2f19400000382000003adfb815000bc000f6cb1000009da76815000009da09281000007ee09281000007ee76815000000000228100005dced3b70000055bf73b70000bc000eb7e40000000000100000000000b7940178c00007b5000005b4ed3b700000002de9281
noncomputable def c1832tr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x501d6fdf300000dced0483000005bf70483000000016f483000bc3adfb9c201799000075da00000b4ed0483000bc9da769c20178c00000a2e000bc0000b63e00005dced0e26000050016fe2600005b4ed0e26000055bf70e26000bc7ee769c2
noncomputable def c1832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 21474837898) c1832tl c1832tr
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 4 5 0x3adfb7ee769da765bf73dced3b4ed35bf70dced0b4ed001d6f0016f000eb0000b0000700000), (unpackWindows 4 4 5 0xbc0178c0000500000), c1832t⟩
theorem c1832tl_closed : every (GhostNGram.checkLocal c1832M c1832S 3) c1832tl.values = true := by
  decide +kernel
theorem c1832tr_closed : every (GhostNGram.checkLocal c1832M c1832S 3) c1832tr.values = true := by
  decide +kernel
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 3) c1832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 21474837898) c1832tl c1832tr (by decide +kernel) c1832tl_closed c1832tr_closed
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 1100269587
noncomputable def c1833tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff003fcc0ff000fc0000000c0c030300fc
noncomputable def c1833tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fc7c33103fc70331000c7003100cc4c331
noncomputable def c1833tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246780) c1833tlll c1833tllr
noncomputable def c1833tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3c800320c0c8fffd0fff73ffdffff4cffd03ff70ffd3ffc7cff10ffc73ff1fffc7cffd
noncomputable def c1833tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c1833tll c1833tlr
noncomputable def c1833trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f3bc0ce00f3b00ce0003b000e00338c0ce
noncomputable def c1833trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f380fcec3f38f3cef0f3833ceccf3bf3ce
noncomputable def c1833trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c1833trll c1833trlr
noncomputable def c1833trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcf3ff33ffcfcff3c3fcccff30ffcfc3f3c0fccc3f3fff383fcecff38ffce00fcc0ff3
noncomputable def c1833tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249806) c1833trl c1833trr
noncomputable def c1833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c1833tl c1833tr
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1833t⟩
theorem c1833tlll_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833tlll.values = true := by
  decide +kernel
theorem c1833tllr_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833tllr.values = true := by
  decide +kernel
theorem c1833tll_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246780) c1833tlll c1833tllr (by decide +kernel) c1833tlll_closed c1833tllr_closed
theorem c1833tlr_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833tlr.values = true := by
  decide +kernel
theorem c1833tl_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c1833tll c1833tlr (by decide +kernel) c1833tll_closed c1833tlr_closed
theorem c1833trll_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833trll.values = true := by
  decide +kernel
theorem c1833trlr_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833trlr.values = true := by
  decide +kernel
theorem c1833trl_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c1833trll c1833trlr (by decide +kernel) c1833trll_closed c1833trlr_closed
theorem c1833trr_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833trr.values = true := by
  decide +kernel
theorem c1833tr_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249806) c1833trl c1833trr (by decide +kernel) c1833trl_closed c1833trr_closed
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c1833tl c1833tr (by decide +kernel) c1833tl_closed c1833tr_closed
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part062
