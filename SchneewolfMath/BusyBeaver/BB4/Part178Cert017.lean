import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c1687M : Machine 4 := unpackMachine4 3308853597
noncomputable def c1687tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cfcc3cf0ffc033000c0c30f0c0f30
noncomputable def c1687tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d03c400dc037cfc0cf0f3cfcf3ffc
noncomputable def c1687tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1687tll c1687tlr
noncomputable def c1687trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3e3f37fcd30fbccd03370cd33373cd
noncomputable def c1687trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3fff3fccc0f3f3cc0cf
noncomputable def c1687tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1687trl c1687trr
noncomputable def c1687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1687tl c1687tr
noncomputable def c1687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1687t⟩
theorem c1687tll_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tll.values = true := by
  decide +kernel
theorem c1687tlr_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tlr.values = true := by
  decide +kernel
theorem c1687tl_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1687tll c1687tlr (by decide +kernel) c1687tll_closed c1687tlr_closed
theorem c1687trl_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687trl.values = true := by
  decide +kernel
theorem c1687trr_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687trr.values = true := by
  decide +kernel
theorem c1687tr_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1687trl c1687trr (by decide +kernel) c1687trl_closed c1687trr_closed
theorem c1687t_closed : every (GhostNGram.checkLocal c1687M c1687S 1) c1687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1687tl c1687tr (by decide +kernel) c1687tl_closed c1687tr_closed
noncomputable def c1687 : VerifiedNonhalting4 := ⟨c1687M,
  GhostNGram.check_neverHalts c1687M c1687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1687t_closed)⟩
noncomputable def c1688M : Machine 4 := unpackMachine4 4588853597
noncomputable def c1688tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333cc0cf0c33c0ccf0f03c000c0f030fc0c0033c
noncomputable def c1688tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf8c03e0c0fb30cd003c700f10c334f0cd
noncomputable def c1688tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62268) c1688tll c1688tlr
noncomputable def c1688trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333cc0cf3c33cc30f330cfb30333c0cf30f3
noncomputable def c1688trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf33ccccf0f33c0ccfcf3cc30cfcc33f0ccf
noncomputable def c1688tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15603) c1688trl c1688trr
noncomputable def c1688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197438) c1688tl c1688tr
noncomputable def c1688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30ccc00), c1688t⟩
theorem c1688tll_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tll.values = true := by
  decide +kernel
theorem c1688tlr_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tlr.values = true := by
  decide +kernel
theorem c1688tl_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62268) c1688tll c1688tlr (by decide +kernel) c1688tll_closed c1688tlr_closed
theorem c1688trl_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688trl.values = true := by
  decide +kernel
theorem c1688trr_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688trr.values = true := by
  decide +kernel
theorem c1688tr_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15603) c1688trl c1688trr (by decide +kernel) c1688trl_closed c1688trr_closed
theorem c1688t_closed : every (GhostNGram.checkLocal c1688M c1688S 2) c1688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197438) c1688tl c1688tr (by decide +kernel) c1688tl_closed c1688tr_closed
noncomputable def c1688 : VerifiedNonhalting4 := ⟨c1688M,
  GhostNGram.check_neverHalts c1688M c1688S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1688t_closed)⟩
noncomputable def c1689M : Machine 4 := unpackMachine4 16108853597
noncomputable def c1689tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f003c30f3cf000c3c30fcc3ff0
noncomputable def c1689tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c34c0df037ffc3cf3f3cf3f00f1
noncomputable def c1689tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c1689tll c1689tlr
noncomputable def c1689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffc0fff3cfff333fff333cfbc33ff34ccdf334fcd30f80f3
noncomputable def c1689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1689tl c1689tr
noncomputable def c1689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1689t⟩
theorem c1689tll_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tll.values = true := by
  decide +kernel
theorem c1689tlr_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tlr.values = true := by
  decide +kernel
theorem c1689tl_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c1689tll c1689tlr (by decide +kernel) c1689tll_closed c1689tlr_closed
theorem c1689tr_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689tr.values = true := by
  decide +kernel
theorem c1689t_closed : every (GhostNGram.checkLocal c1689M c1689S 1) c1689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1689tl c1689tr (by decide +kernel) c1689tl_closed c1689tr_closed
noncomputable def c1689 : VerifiedNonhalting4 := ⟨c1689M,
  GhostNGram.check_neverHalts c1689M c1689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1689t_closed)⟩
noncomputable def c1690M : Machine 4 := unpackMachine4 17388853597
noncomputable def c1690tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0f8333e3c337f0cd0c0f8f33cfccf3f03c000c3f0300ccf000f1
noncomputable def c1690tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcffff3fff0ff033fc3cff3c3cff0f3fccf8f033fc0ccf0ff
noncomputable def c1690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c1690tl c1690tr
noncomputable def c1690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1690t⟩
theorem c1690tl_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690tl.values = true := by
  decide +kernel
theorem c1690tr_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690tr.values = true := by
  decide +kernel
theorem c1690t_closed : every (GhostNGram.checkLocal c1690M c1690S 2) c1690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c1690tl c1690tr (by decide +kernel) c1690tl_closed c1690tr_closed
noncomputable def c1690 : VerifiedNonhalting4 := ⟨c1690M,
  GhostNGram.check_neverHalts c1690M c1690S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1690t_closed)⟩
noncomputable def c1691M : Machine 4 := unpackMachine4 749021237
noncomputable def c1691tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xb2747588b8000b200f588b8000b2c3b588b8000b21c7588b8baea80000018000000000001800156700000180ab567000001802dd750000040c
noncomputable def c1691tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x2dd75c3a318e82dd75000718e82dd75d61d18e82dd7500e318e82dd7576b0e8e8000b20007a8e02dd75000038e82dd751eb0e8e82dd758eb0e8e8
noncomputable def c1691tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 766860691640) c1691tlll c1691tllr
noncomputable def c1691tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xab00003d1d0000076b0e715000008eb0e7150000000f5871500000d61ce2812dd75746318e82dd758c6318e80000000003281000001eb0e281
noncomputable def c1691tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xb78c63ac2d000b7c3a3ac2d000b71c63ac2d000b77463ac2d000b7d61dac2d2dd75000036a1000050007ac2dbaead0007ac2d000b700e3ac2d
noncomputable def c1691tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1642305299692829) c1691tlrl c1691tlrr
noncomputable def c1691tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 806445010589928) c1691tll c1691tlr
noncomputable def c1691trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x16ebc3a31d55016eb00071d55016ebd61d1d55016eb00e31d550000500f51bc9000051eb11bc90000576b11bc9000058eb11bc9016eb1eb0ed55
noncomputable def c1691trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x51eb0e93a000058c75875d000050000058ebaead0000058e000051c75875d016eb74631d55016eb8c631d5500005c3b5875d000057475875d
noncomputable def c1691trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25199049383253) c1691trll c1691trlr
noncomputable def c1691trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xab00000383000b7747585c6000b78c7585c6000b70007a5c6000b7c3b585c6000058eb0e93a0000500f5893a000b700f585c6000b71c7585c6
noncomputable def c1691trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x16eb00003aeb016eb7463aae3016eb8c63aae3016ebc3a3aae3016eb0007aae3016ebd61daae3016eb00e3aae3016eb1c63aae3
noncomputable def c1691trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1642305299678083) c1691trrl c1691trrr
noncomputable def c1691tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23466142010) c1691trl c1691trr
noncomputable def c1691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 806444550424373) c1691tl c1691tr
noncomputable def c1691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 24 4 5 0x8c63a7463a1c63ac3a3a00e3ad61da0007a8c758747581c758c3b5800f588c631746311c631c3a3100e31d61d1000718eb0e76b0e1eb0e0000300000), (unpackWindows 8 4 5 0xb72dd75baead016eb5d5ab000ab0000500000), c1691t⟩
theorem c1691tlll_closed : every (GhostNGram.checkLocal c1691M c1691S 3) c1691tlll.values = true := by
  decide +kernel
theorem c1691tllr_closed : every (GhostNGram.checkLocal c1691M c1691S 3) c1691tllr.values = true := by
  decide +kernel
theorem c1691tll_closed : every (GhostNGram.checkLocal c1691M c1691S 3) c1691tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 766860691640) c1691tlll c1691tllr (by decide +kernel) c1691tlll_closed c1691tllr_closed
theorem c1691tlrl_closed : every (GhostNGram.checkLocal c1691M c1691S 3) c1691tlrl.values = true := by
  decide +kernel
theorem c1691tlrr_closed : every (GhostNGram.checkLocal c1691M c1691S 3) c1691tlrr.values = true := by
  decide +kernel
theorem c1691tlr_closed : every (GhostNGram.checkLocal c1691M c1691S 3) c1691tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1642305299692829) c1691tlrl c1691tlrr (by decide +kernel) c1691tlrl_closed c1691tlrr_closed
theorem c1691tl_closed : every (GhostNGram.checkLocal c1691M c1691S 3) c1691tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 806445010589928) c1691tll c1691tlr (by decide +kernel) c1691tll_closed c1691tlr_closed
theorem c1691trll_closed : every (GhostNGram.checkLocal c1691M c1691S 3) c1691trll.values = true := by
  decide +kernel
theorem c1691trlr_closed : every (GhostNGram.checkLocal c1691M c1691S 3) c1691trlr.values = true := by
  decide +kernel
theorem c1691trl_closed : every (GhostNGram.checkLocal c1691M c1691S 3) c1691trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25199049383253) c1691trll c1691trlr (by decide +kernel) c1691trll_closed c1691trlr_closed
theorem c1691trrl_closed : every (GhostNGram.checkLocal c1691M c1691S 3) c1691trrl.values = true := by
  decide +kernel
theorem c1691trrr_closed : every (GhostNGram.checkLocal c1691M c1691S 3) c1691trrr.values = true := by
  decide +kernel
theorem c1691trr_closed : every (GhostNGram.checkLocal c1691M c1691S 3) c1691trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1642305299678083) c1691trrl c1691trrr (by decide +kernel) c1691trrl_closed c1691trrr_closed
theorem c1691tr_closed : every (GhostNGram.checkLocal c1691M c1691S 3) c1691tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23466142010) c1691trl c1691trr (by decide +kernel) c1691trl_closed c1691trr_closed
theorem c1691t_closed : every (GhostNGram.checkLocal c1691M c1691S 3) c1691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 806444550424373) c1691tl c1691tr (by decide +kernel) c1691tl_closed c1691tr_closed
noncomputable def c1691 : VerifiedNonhalting4 := ⟨c1691M,
  GhostNGram.check_neverHalts c1691M c1691S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1691t_closed)⟩
noncomputable def c1692M : Machine 4 := unpackMachine4 749021257
noncomputable def c1692tllll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x6ddf48439a9c0000b400f9a9c06ddf400f9a9c0000b48439a9c02e5a9000001800000000000180ba8a600000180015a9000001802e5b70000050c
noncomputable def c1692tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x2e5b7e6a109f0000b40007c9e82e5b7000039f07e5b7000039f0000b49cf9a9c06ddf41cf9a9c0000b484f9a9c06ddf484f9a9c06ddf49cf9a9c0
noncomputable def c1692tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 773580237248) c1692tllll c1692tlllr
noncomputable def c1692tllrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x2e5b71ce739f07e5b700e739f02e5b7842739f07e5b7842739f07e5b7d42139f02e5b7000739f07e5b7000739f02e5b7d42139f02e5b700e739f0
noncomputable def c1692tllrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1f350281000000000328100000e6a102817e5b79ce739f02e5b784e739f07e5b784e739f02e5b79ce739f0cb6ea00000281
noncomputable def c1692tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2222899463666160) c1692tllrl c1692tllrr
noncomputable def c1692tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2222902848063984) c1692tlll c1692tllr
noncomputable def c1692tlrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x172d00003e250000000f9a8156dd4500003c99000ad00003e25000009f350815cb6ea1f3508150000087350815cb6ea87350815cb6ea9f350815
noncomputable def c1692tlrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xba8b900e7cd35ba8b9d421cd35000b900e7cd35ba8b90007cd352e5b7e6a107a9000050007cd35000b90007cd35000b9d421cd35
noncomputable def c1692tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1432856924536357) c1692tlrll c1692tlrlr
noncomputable def c1692tlrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x6ddf984e7cd356ddf91ce7cd35000b984e7cd35ba8b984e7cd35000b91ce7cd35000b98427cd35ba8b98427cd356ddf98427cd35ba8b91ce7cd35
noncomputable def c1692tlrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x59f353cd10000587353cd1cb6ef87353cd1000051f353cd1ba8b99ce7cd356ddf99ce7cd352e5b79f35083dcb6ef1f353cd1
noncomputable def c1692tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 797201386805) c1692tlrrl c1692tlrrr
noncomputable def c1692tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1932911392050485) c1692tlrl c1692tlrr
noncomputable def c1692tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 523569173) c1692tll c1692tlr
noncomputable def c1692trlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xbbf2dd4213e5dbbf2d00073e5d0172dd4213e5d5172dd4213e5d0172d00073e5d0000500f93cd10172de6a10e5d5172de6a10e5d5172d00073e5d
noncomputable def c1692trllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xbbf2d1ce73e5d0172d1ce73e5d5172d1ce73e5d5172d84273e5d5172d00e73e5dbbf2d00e73e5d0172d84273e5dbbf2d84273e5d
noncomputable def c1692trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25482056121949) c1692trlll c1692trllr
noncomputable def c1692trlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x6dd458439a8650000500f9a8656dd4500f9a865000058439a8655172d9ce73e5d5172d84e73e5dbbf2d84e73e5d0172d9ce73e5dbbf2d9ce73e5d
noncomputable def c1692trlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xcb6ef9cf9a865000059cf9a8656dd459cf9a8656dd4584f9a8656dd451cf9a865cb6ef1cf9a8650000584f9a865cb6ef84f9a865
noncomputable def c1692trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 21960960101) c1692trlrl c1692trlrr
noncomputable def c1692trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25484270714461) c1692trll c1692trlr
noncomputable def c1692trrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x500f9aa42cb6ef87350a42000059f350a42cb6ef9f350a42cb6ef1f350a42000050000068eba8b90000068e000051f350a420000587350a42
noncomputable def c1692trrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xb99cf9a6ce000b984f9a6ce6ddf984f9a6ce000b91cf9a6ce6ddf900f9a6ce000b98439a6ce6ddf98439a6ce6ddf91cf9a6ce
noncomputable def c1692trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 794585310926) c1692trrll c1692trrlr
noncomputable def c1692trrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xbbf2d00e7cbeb0172dd421cbebbbf2dd421cbeb0172d00e7cbeb0172d0007cbeb000b90007c6ce000ad000004835172d00000483bbf2d0007cbeb
noncomputable def c1692trrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x172d00003bf30172d9ce7cbebbbf2d9ce7cbeb0172d84e7cbebbbf2d8427cbeb0172d1ce7cbebbbf2d1ce7cbebbbf2d84e7cbeb
noncomputable def c1692trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25484258167787) c1692trrrl c1692trrrr
noncomputable def c1692trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1932914010465998) c1692trrl c1692trrr
noncomputable def c1692tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1932138282746626) c1692trl c1692trr
noncomputable def c1692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3578840005033169) c1692tl c1692tr
noncomputable def c1692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 25 4 5 0x9ce7c84e7c1ce7c8427c00e7cd421c0007c9cf9a84f9a1cf9a8439a00f9a9ce7384e731ce738427300e73d4213000739f350873501f350e6a100000300000), (unpackWindows 13 4 5 0x6ddf9ba8b9000b92e5b7cb6efbbf2d5172d0172d000adcb6ea6dd450000500000), c1692t⟩
theorem c1692tllll_closed : every (GhostNGram.checkLocal c1692M c1692S 3) c1692tllll.values = true := by
  decide +kernel
theorem c1692tlllr_closed : every (GhostNGram.checkLocal c1692M c1692S 3) c1692tlllr.values = true := by
  decide +kernel
theorem c1692tlll_closed : every (GhostNGram.checkLocal c1692M c1692S 3) c1692tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 773580237248) c1692tllll c1692tlllr (by decide +kernel) c1692tllll_closed c1692tlllr_closed
theorem c1692tllrl_closed : every (GhostNGram.checkLocal c1692M c1692S 3) c1692tllrl.values = true := by
  decide +kernel
theorem c1692tllrr_closed : every (GhostNGram.checkLocal c1692M c1692S 3) c1692tllrr.values = true := by
  decide +kernel
theorem c1692tllr_closed : every (GhostNGram.checkLocal c1692M c1692S 3) c1692tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2222899463666160) c1692tllrl c1692tllrr (by decide +kernel) c1692tllrl_closed c1692tllrr_closed
theorem c1692tll_closed : every (GhostNGram.checkLocal c1692M c1692S 3) c1692tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2222902848063984) c1692tlll c1692tllr (by decide +kernel) c1692tlll_closed c1692tllr_closed
theorem c1692tlrll_closed : every (GhostNGram.checkLocal c1692M c1692S 3) c1692tlrll.values = true := by
  decide +kernel
theorem c1692tlrlr_closed : every (GhostNGram.checkLocal c1692M c1692S 3) c1692tlrlr.values = true := by
  decide +kernel
theorem c1692tlrl_closed : every (GhostNGram.checkLocal c1692M c1692S 3) c1692tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1432856924536357) c1692tlrll c1692tlrlr (by decide +kernel) c1692tlrll_closed c1692tlrlr_closed
theorem c1692tlrrl_closed : every (GhostNGram.checkLocal c1692M c1692S 3) c1692tlrrl.values = true := by
  decide +kernel
theorem c1692tlrrr_closed : every (GhostNGram.checkLocal c1692M c1692S 3) c1692tlrrr.values = true := by
  decide +kernel
theorem c1692tlrr_closed : every (GhostNGram.checkLocal c1692M c1692S 3) c1692tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 797201386805) c1692tlrrl c1692tlrrr (by decide +kernel) c1692tlrrl_closed c1692tlrrr_closed
theorem c1692tlr_closed : every (GhostNGram.checkLocal c1692M c1692S 3) c1692tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1932911392050485) c1692tlrl c1692tlrr (by decide +kernel) c1692tlrl_closed c1692tlrr_closed
theorem c1692tl_closed : every (GhostNGram.checkLocal c1692M c1692S 3) c1692tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 523569173) c1692tll c1692tlr (by decide +kernel) c1692tll_closed c1692tlr_closed
theorem c1692trlll_closed : every (GhostNGram.checkLocal c1692M c1692S 3) c1692trlll.values = true := by
  decide +kernel
theorem c1692trllr_closed : every (GhostNGram.checkLocal c1692M c1692S 3) c1692trllr.values = true := by
  decide +kernel
theorem c1692trll_closed : every (GhostNGram.checkLocal c1692M c1692S 3) c1692trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25482056121949) c1692trlll c1692trllr (by decide +kernel) c1692trlll_closed c1692trllr_closed
theorem c1692trlrl_closed : every (GhostNGram.checkLocal c1692M c1692S 3) c1692trlrl.values = true := by
  decide +kernel
theorem c1692trlrr_closed : every (GhostNGram.checkLocal c1692M c1692S 3) c1692trlrr.values = true := by
  decide +kernel
theorem c1692trlr_closed : every (GhostNGram.checkLocal c1692M c1692S 3) c1692trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 21960960101) c1692trlrl c1692trlrr (by decide +kernel) c1692trlrl_closed c1692trlrr_closed
theorem c1692trl_closed : every (GhostNGram.checkLocal c1692M c1692S 3) c1692trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25484270714461) c1692trll c1692trlr (by decide +kernel) c1692trll_closed c1692trlr_closed
theorem c1692trrll_closed : every (GhostNGram.checkLocal c1692M c1692S 3) c1692trrll.values = true := by
  decide +kernel
theorem c1692trrlr_closed : every (GhostNGram.checkLocal c1692M c1692S 3) c1692trrlr.values = true := by
  decide +kernel
theorem c1692trrl_closed : every (GhostNGram.checkLocal c1692M c1692S 3) c1692trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 794585310926) c1692trrll c1692trrlr (by decide +kernel) c1692trrll_closed c1692trrlr_closed
theorem c1692trrrl_closed : every (GhostNGram.checkLocal c1692M c1692S 3) c1692trrrl.values = true := by
  decide +kernel
theorem c1692trrrr_closed : every (GhostNGram.checkLocal c1692M c1692S 3) c1692trrrr.values = true := by
  decide +kernel
theorem c1692trrr_closed : every (GhostNGram.checkLocal c1692M c1692S 3) c1692trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25484258167787) c1692trrrl c1692trrrr (by decide +kernel) c1692trrrl_closed c1692trrrr_closed
theorem c1692trr_closed : every (GhostNGram.checkLocal c1692M c1692S 3) c1692trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1932914010465998) c1692trrl c1692trrr (by decide +kernel) c1692trrl_closed c1692trrr_closed
theorem c1692tr_closed : every (GhostNGram.checkLocal c1692M c1692S 3) c1692tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1932138282746626) c1692trl c1692trr (by decide +kernel) c1692trl_closed c1692trr_closed
theorem c1692t_closed : every (GhostNGram.checkLocal c1692M c1692S 3) c1692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3578840005033169) c1692tl c1692tr (by decide +kernel) c1692tl_closed c1692tr_closed
noncomputable def c1692 : VerifiedNonhalting4 := ⟨c1692M,
  GhostNGram.check_neverHalts c1692M c1692S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1692t_closed)⟩
noncomputable def c1693M : Machine 4 := unpackMachine4 749021277
noncomputable def c1693tl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x7e5b71f3507a9bab2d00003e252e5b71f3507a9cb6ea00003c99000001f3502810000000f9a815000ad00003e256ddf40007c9e87e5b70000050c000b40007c9e8565a90000018000000000001806dd4600000180015a9000001802e5b70000050c0000000003281
noncomputable def c1693tr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0xbbf2d00003bf3bab2d000004830172d00003bf36ddf90007c6cecb6ef00f9aa42000b90007c6ce000ad000004836dd590000068ecb6ea00000302000050000068ecb6ef00f93cd16dd590007cd350000500f93cd1cb6ea00f9a8650000500f9aa42
noncomputable def c1693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 21475347765) c1693tl c1693tr
noncomputable def c1693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 4 5 0x7c00f9a0000300000), (unpackWindows 13 4 5 0x6ddf96dd59000b97e5b72e5b7cb6efbbf2dbab2d0172d000adcb6ea0000500000), c1693t⟩
theorem c1693tl_closed : every (GhostNGram.checkLocal c1693M c1693S 3) c1693tl.values = true := by
  decide +kernel
theorem c1693tr_closed : every (GhostNGram.checkLocal c1693M c1693S 3) c1693tr.values = true := by
  decide +kernel
theorem c1693t_closed : every (GhostNGram.checkLocal c1693M c1693S 3) c1693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 21475347765) c1693tl c1693tr (by decide +kernel) c1693tl_closed c1693tr_closed
noncomputable def c1693 : VerifiedNonhalting4 := ⟨c1693M,
  GhostNGram.check_neverHalts c1693M c1693S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1693t_closed)⟩
noncomputable def c1694M : Machine 4 := unpackMachine4 749021297
noncomputable def c1694tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5d50000f4740558003d1d00003d61c5400000032810001ac38a05b240003d1dbaea00010324d9000040cab640001032a8380001800000000060248380001802ace0000600059007a8e0
noncomputable def c1694tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5580003832dd6000ebadb2400003836c9a000e5a9756800396a5d500000e0c002800058e000a3d624e8002807ac2dab6401e9a86eba807a6a1000a3d46f2405b807a5c6
noncomputable def c1694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2532152157857) c1694tl c1694tr
noncomputable def c1694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf43d600018000), (unpackWindows 12 3 5 0x16f75d6ad949b25d5ad934b7580ab5d50d9200028000), c1694t⟩
theorem c1694tl_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694tl.values = true := by
  decide +kernel
theorem c1694tr_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694tr.values = true := by
  decide +kernel
theorem c1694t_closed : every (GhostNGram.checkLocal c1694M c1694S 2) c1694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2532152157857) c1694tl c1694tr (by decide +kernel) c1694tl_closed c1694tr_closed
noncomputable def c1694 : VerifiedNonhalting4 := ⟨c1694M,
  GhostNGram.check_neverHalts c1694M c1694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1694t_closed)⟩
noncomputable def c1695M : Machine 4 := unpackMachine4 749021337
noncomputable def c1695tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3030cc3f33033cc0cc30000c0c030fc0c3fc30
noncomputable def c1695tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf030f00cfc030000cff3c3f3f0fffc0300c
noncomputable def c1695tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c1695tlll c1695tllr
noncomputable def c1695tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffccfc333fcccfcf30ff0cff030f30cfcc33ff0c
noncomputable def c1695tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3034f00dfc034000d003c430f10f3c4300d
noncomputable def c1695tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1695tlrl c1695tlrr
noncomputable def c1695tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64524) c1695tll c1695tlr
noncomputable def c1695trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cd0fc34ff0dffc34f30d3f037fc0d0cc37f30d
noncomputable def c1695trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00bffcd0c00bf3cd3f337fccd3cf34ffcd
noncomputable def c1695trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c1695trll c1695trlr
noncomputable def c1695trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0ccf033fc0ccf33e3c0f83c3e3f0f8ff3e
noncomputable def c1695trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcffcf3fcfcfff333cccff3333fccff0f3
noncomputable def c1695trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261171) c1695trrl c1695trrr
noncomputable def c1695tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1695trl c1695trr
noncomputable def c1695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c1695tl c1695tr
noncomputable def c1695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c1695t⟩
theorem c1695tlll_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695tlll.values = true := by
  decide +kernel
theorem c1695tllr_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695tllr.values = true := by
  decide +kernel
theorem c1695tll_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c1695tlll c1695tllr (by decide +kernel) c1695tlll_closed c1695tllr_closed
theorem c1695tlrl_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695tlrl.values = true := by
  decide +kernel
theorem c1695tlrr_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695tlrr.values = true := by
  decide +kernel
theorem c1695tlr_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1695tlrl c1695tlrr (by decide +kernel) c1695tlrl_closed c1695tlrr_closed
theorem c1695tl_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64524) c1695tll c1695tlr (by decide +kernel) c1695tll_closed c1695tlr_closed
theorem c1695trll_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695trll.values = true := by
  decide +kernel
theorem c1695trlr_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695trlr.values = true := by
  decide +kernel
theorem c1695trl_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c1695trll c1695trlr (by decide +kernel) c1695trll_closed c1695trlr_closed
theorem c1695trrl_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695trrl.values = true := by
  decide +kernel
theorem c1695trrr_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695trrr.values = true := by
  decide +kernel
theorem c1695trr_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261171) c1695trrl c1695trrr (by decide +kernel) c1695trrl_closed c1695trrr_closed
theorem c1695tr_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1695trl c1695trr (by decide +kernel) c1695trl_closed c1695trr_closed
theorem c1695t_closed : every (GhostNGram.checkLocal c1695M c1695S 2) c1695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c1695tl c1695tr (by decide +kernel) c1695tl_closed c1695tr_closed
noncomputable def c1695 : VerifiedNonhalting4 := ⟨c1695M,
  GhostNGram.check_neverHalts c1695M c1695S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1695t_closed)⟩
noncomputable def c1696M : Machine 4 := unpackMachine4 749021357
noncomputable def c1696tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcc33f00cff033f3f0fc3c3fcf0fffc0cf3030cc3f330330c00030300c3f030ff0c3ff30
noncomputable def c1696tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff0343c0d3f037f00d0c034f00d030343cf1003c430f1fff33f0ccff333f3cc000c4000d
noncomputable def c1696tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261900) c1696tll c1696tlr
noncomputable def c1696trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0f830020f008ffcd3cf37f3cdfff34fccd3c337f0cd3fc34f30dfcc343f0dffc37fccd
noncomputable def c1696trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcffcf3fcfcfff33fccccff33fc3cffc33fc0ccfc333fcf83c3e3f0f8f33e3c0ccf333
noncomputable def c1696tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1696trl c1696trr
noncomputable def c1696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1696tl c1696tr
noncomputable def c1696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c1696t⟩
theorem c1696tll_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696tll.values = true := by
  decide +kernel
theorem c1696tlr_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696tlr.values = true := by
  decide +kernel
theorem c1696tl_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261900) c1696tll c1696tlr (by decide +kernel) c1696tll_closed c1696tlr_closed
theorem c1696trl_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696trl.values = true := by
  decide +kernel
theorem c1696trr_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696trr.values = true := by
  decide +kernel
theorem c1696tr_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1696trl c1696trr (by decide +kernel) c1696trl_closed c1696trr_closed
theorem c1696t_closed : every (GhostNGram.checkLocal c1696M c1696S 2) c1696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1696tl c1696tr (by decide +kernel) c1696tl_closed c1696tr_closed
noncomputable def c1696 : VerifiedNonhalting4 := ⟨c1696M,
  GhostNGram.check_neverHalts c1696M c1696S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1696t_closed)⟩
noncomputable def c1697M : Machine 4 := unpackMachine4 749021377
noncomputable def c1697tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc0c330fccc0cc30000c0c030fc0c3fc30
noncomputable def c1697tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc33fc0cfcc33fff0fc3c3fcf0fcfc3f00c
noncomputable def c1697tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261936) c1697tlll c1697tllr
noncomputable def c1697tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3430f10f3c40031ff333f3ccfff3000f1
noncomputable def c1697tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc37fc0d0cc343c0d3c037f00d03034fc0d
noncomputable def c1697tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1697tlrl c1697tlrr
noncomputable def c1697tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c1697tll c1697tlr
noncomputable def c1697trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf34fccdff334f0cd0fc34ff0dffc37f0cd
noncomputable def c1697trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f8f03efc0f83c023ff37ffcd0c008303e
noncomputable def c1697trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c1697trll c1697trlr
noncomputable def c1697trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0ccf033fc0ccff3eff0f8f33efccfbff3e
noncomputable def c1697trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcffcf3fcfcfff333cccff3333fccff0f3
noncomputable def c1697trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261171) c1697trrl c1697trrr
noncomputable def c1697tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64574) c1697trl c1697trr
noncomputable def c1697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258829) c1697tl c1697tr
noncomputable def c1697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c1697t⟩
theorem c1697tlll_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697tlll.values = true := by
  decide +kernel
theorem c1697tllr_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697tllr.values = true := by
  decide +kernel
theorem c1697tll_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261936) c1697tlll c1697tllr (by decide +kernel) c1697tlll_closed c1697tllr_closed
theorem c1697tlrl_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697tlrl.values = true := by
  decide +kernel
theorem c1697tlrr_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697tlrr.values = true := by
  decide +kernel
theorem c1697tlr_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1697tlrl c1697tlrr (by decide +kernel) c1697tlrl_closed c1697tlrr_closed
theorem c1697tl_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c1697tll c1697tlr (by decide +kernel) c1697tll_closed c1697tlr_closed
theorem c1697trll_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697trll.values = true := by
  decide +kernel
theorem c1697trlr_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697trlr.values = true := by
  decide +kernel
theorem c1697trl_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c1697trll c1697trlr (by decide +kernel) c1697trll_closed c1697trlr_closed
theorem c1697trrl_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697trrl.values = true := by
  decide +kernel
theorem c1697trrr_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697trrr.values = true := by
  decide +kernel
theorem c1697trr_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261171) c1697trrl c1697trrr (by decide +kernel) c1697trrl_closed c1697trrr_closed
theorem c1697tr_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64574) c1697trl c1697trr (by decide +kernel) c1697trl_closed c1697trr_closed
theorem c1697t_closed : every (GhostNGram.checkLocal c1697M c1697S 2) c1697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258829) c1697tl c1697tr (by decide +kernel) c1697tl_closed c1697tr_closed
noncomputable def c1697 : VerifiedNonhalting4 := ⟨c1697M,
  GhostNGram.check_neverHalts c1697M c1697S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1697t_closed)⟩
noncomputable def c1698M : Machine 4 := unpackMachine4 749021437
noncomputable def c1698tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccf3f03cff0f3f3f0fc3c3fcf0fffc0cf3030cc3f330330c00030300c3f030ff0c3ff30
noncomputable def c1698tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff0343c0d3f037f00d0c034f00d030343cf1003c430f1ffff3f0fcff3f3f3fc000c4000d
noncomputable def c1698tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261948) c1698tll c1698tlr
noncomputable def c1698trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0f830020f008ffcd3cf37f3cdfff34fccd3c337f0cd3fc34f30dfcc343f0dffc37fccd
noncomputable def c1698trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcffcf3fcfcfff33fccccff33fc3cffc33fc0ccfc333fcf83c3e3f0f8f33e3c0ccf333
noncomputable def c1698tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1698trl c1698trr
noncomputable def c1698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1698tl c1698tr
noncomputable def c1698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c1698t⟩
theorem c1698tll_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698tll.values = true := by
  decide +kernel
theorem c1698tlr_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698tlr.values = true := by
  decide +kernel
theorem c1698tl_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261948) c1698tll c1698tlr (by decide +kernel) c1698tll_closed c1698tlr_closed
theorem c1698trl_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698trl.values = true := by
  decide +kernel
theorem c1698trr_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698trr.values = true := by
  decide +kernel
theorem c1698tr_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1698trl c1698trr (by decide +kernel) c1698trl_closed c1698trr_closed
theorem c1698t_closed : every (GhostNGram.checkLocal c1698M c1698S 2) c1698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1698tl c1698tr (by decide +kernel) c1698tl_closed c1698tr_closed
noncomputable def c1698 : VerifiedNonhalting4 := ⟨c1698M,
  GhostNGram.check_neverHalts c1698M c1698S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1698t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
