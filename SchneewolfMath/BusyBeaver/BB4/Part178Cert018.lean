import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c1699M : Machine 4 := unpackMachine4 749021457
noncomputable def c1699tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x2e5b7000039f02e5b7d420e9f0000b49cf9a9c0000b41cf9a9c0000b474f9a9c0000b40007c9e82e5b70000058c000b400f9a9c0015a9000001800000000000180baca6000001802e5a900000180000b483b9a9c0
noncomputable def c1699tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x1f350815cb6eb1f350815000000000328100000e6a10281000001f3502812e5b774e739f02e5b79ce739f02e5b783a739f02e5b7841d39f02e5b700e739f02e5b71ce739f0cb6eb00000281
noncomputable def c1699tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 815524095670768) c1699tlll c1699tllr
noncomputable def c1699tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xb90007cd35bacb90007cd355972d00003e252e5b7e6a1072d000050007cd356dd6500003c99000ad00003e25cb6eb9f350815cb6eb77350815000009f3508150000000f9a8150172d00003e25
noncomputable def c1699tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xbacb99ce7cd35000051f353cd1000b974e7cd35bacb974e7cd35000b99ce7cd35bacb983a7cd35000b91ce7cd35bacb900e7cd35bacb9841dcd35000b900e7cd35000b983a7cd35bacb91ce7cd35
noncomputable def c1699tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 796785495349) c1699tlrl c1699tlrr
noncomputable def c1699tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1999964181) c1699tll c1699tlr
noncomputable def c1699trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x172d83a73e5d5972d83a73e5d5972d841d3e5d0172d00e73e5d5972d00e73e5d0172d00073e5d5972d00073e5d0172dd420ee5d000059f353cd10000500f93cd15972dd420ee5d0172d841d3e5d
noncomputable def c1699trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x6dd651cf9a8650000574f9a8650000583b9a8656dd6583b9a865000051cf9a8655972d9ce73e5d0000500f9a8655972d74e73e5d5972d1ce73e5d0172d74e73e5d0172d9ce73e5d6dd6500f9a865
noncomputable def c1699trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25482525883997) c1699trll c1699trlr
noncomputable def c1699trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xb983b9a6ce000b91cf9a6ce000059f350a420000500f9aa42000b900f9a6cebacb90000068e000051f350a426dd6500000302000059cf9a8656dd659cf9a865000050000068e0000577350a42
noncomputable def c1699trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x172d9ce7cbeb0172d00003bf30172d83a7cbeb0172d1ce7cbeb0172d74e7cbeb0172d0007cbeb0172d841dcbeb000ad00000483000b99cf9a6ce000b90007c6ce5972d000004830172d00e7cbeb
noncomputable def c1699trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 796531467982) c1699trrl c1699trrr
noncomputable def c1699tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1932277684217957) c1699trl c1699trr
noncomputable def c1699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23474814161) c1699tl c1699tr
noncomputable def c1699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 26 4 5 0x9ce7c74e7c1ce7c83a7c00e7c841dc0007c9cf9a74f9a1cf9a83b9a00f9a9ce7374e731ce7383a7300e73841d3000739f350773501f350e6a10d420e0000300000), (unpackWindows 10 4 5 0xbacb9000b92e5b75972d0172d000adcb6eb6dd650000500000), c1699t⟩
theorem c1699tlll_closed : every (GhostNGram.checkLocal c1699M c1699S 3) c1699tlll.values = true := by
  decide +kernel
theorem c1699tllr_closed : every (GhostNGram.checkLocal c1699M c1699S 3) c1699tllr.values = true := by
  decide +kernel
theorem c1699tll_closed : every (GhostNGram.checkLocal c1699M c1699S 3) c1699tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 815524095670768) c1699tlll c1699tllr (by decide +kernel) c1699tlll_closed c1699tllr_closed
theorem c1699tlrl_closed : every (GhostNGram.checkLocal c1699M c1699S 3) c1699tlrl.values = true := by
  decide +kernel
theorem c1699tlrr_closed : every (GhostNGram.checkLocal c1699M c1699S 3) c1699tlrr.values = true := by
  decide +kernel
theorem c1699tlr_closed : every (GhostNGram.checkLocal c1699M c1699S 3) c1699tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 796785495349) c1699tlrl c1699tlrr (by decide +kernel) c1699tlrl_closed c1699tlrr_closed
theorem c1699tl_closed : every (GhostNGram.checkLocal c1699M c1699S 3) c1699tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1999964181) c1699tll c1699tlr (by decide +kernel) c1699tll_closed c1699tlr_closed
theorem c1699trll_closed : every (GhostNGram.checkLocal c1699M c1699S 3) c1699trll.values = true := by
  decide +kernel
theorem c1699trlr_closed : every (GhostNGram.checkLocal c1699M c1699S 3) c1699trlr.values = true := by
  decide +kernel
theorem c1699trl_closed : every (GhostNGram.checkLocal c1699M c1699S 3) c1699trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25482525883997) c1699trll c1699trlr (by decide +kernel) c1699trll_closed c1699trlr_closed
theorem c1699trrl_closed : every (GhostNGram.checkLocal c1699M c1699S 3) c1699trrl.values = true := by
  decide +kernel
theorem c1699trrr_closed : every (GhostNGram.checkLocal c1699M c1699S 3) c1699trrr.values = true := by
  decide +kernel
theorem c1699trr_closed : every (GhostNGram.checkLocal c1699M c1699S 3) c1699trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 796531467982) c1699trrl c1699trrr (by decide +kernel) c1699trrl_closed c1699trrr_closed
theorem c1699tr_closed : every (GhostNGram.checkLocal c1699M c1699S 3) c1699tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1932277684217957) c1699trl c1699trr (by decide +kernel) c1699trl_closed c1699trr_closed
theorem c1699t_closed : every (GhostNGram.checkLocal c1699M c1699S 3) c1699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23474814161) c1699tl c1699tr (by decide +kernel) c1699tl_closed c1699tr_closed
noncomputable def c1699 : VerifiedNonhalting4 := ⟨c1699M,
  GhostNGram.check_neverHalts c1699M c1699S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1699t_closed)⟩
noncomputable def c1700M : Machine 4 := unpackMachine4 749021477
noncomputable def c1700tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xb474f9a9c0000b400f9a9c0000b483b9a9c0000b41cf9a9c05e5a90000018000000000001806dd6600000180015a9000001802e5b70000058c
noncomputable def c1700tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x2e5b774e739f02e5b700e739f02e5b783a739f02e5b71ce739f02e5b7000739f0000b40007c9e82e5b7000039f02e5b7e6a0e9f02e5b7d41d39f0
noncomputable def c1700tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 775727720896) c1700tlll c1700tllr
noncomputable def c1700tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xbaf2d00003e250000000f9a815cb6eb00003c99000ad00003e250000077350815000000000328100000e6a10281000001f350281000009f350815
noncomputable def c1700tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x51f353cd1000b91ce7cd35000b974e7cd35000b99ce7cd35000b900e7cd35000050007cd356dd790007cd35000b9d41dcd35000b983a7cd35
noncomputable def c1700tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 815524618766125) c1700tlrl c1700tlrr
noncomputable def c1700tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 815526727596528) c1700tll c1700tlr
noncomputable def c1700trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x172d74e73e5d0172d00e73e5d0172d83a73e5d0172d1ce73e5d0172d00073e5d000059f353cd10000500f93cd10172de6a0ee5d0172dd41d3e5d
noncomputable def c1700trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x51f350a42cb6eb00000302000050000068e6dd790000068e0000574f9a865cb6eb00f9a8650000583b9a865000051cf9a865000059cf9a865
noncomputable def c1700trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25484673367645) c1700trll c1700trlr
noncomputable def c1700trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xad00000483000b974f9a6ce000b99cf9a6ce000b90007c6ce000b983b9a6ce000059f350a420000500f9aa42000b900f9a6ce000b91cf9a6ce
noncomputable def c1700trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x172d00003bf30172d74e7cbeb0172d9ce7cbeb0172d83a7cbeb0172d0007cbeb0172dd41dcbeb0172d00e7cbeb0172d1ce7cbeb
noncomputable def c1700trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3288832552207491) c1700trrl c1700trrr
noncomputable def c1700tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23474801218) c1700trl c1700trr
noncomputable def c1700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23474814161) c1700tl c1700tr
noncomputable def c1700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 25 4 5 0x9ce7c74e7c1ce7c83a7c00e7cd41dc0007c9cf9a74f9a1cf9a83b9a00f9a9ce7374e731ce7383a7300e73d41d3000739f350773501f350e6a0e0000300000), (unpackWindows 9 4 5 0x6dd79000b92e5b7baf2d0172d000adcb6eb0000500000), c1700t⟩
theorem c1700tlll_closed : every (GhostNGram.checkLocal c1700M c1700S 3) c1700tlll.values = true := by
  decide +kernel
theorem c1700tllr_closed : every (GhostNGram.checkLocal c1700M c1700S 3) c1700tllr.values = true := by
  decide +kernel
theorem c1700tll_closed : every (GhostNGram.checkLocal c1700M c1700S 3) c1700tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 775727720896) c1700tlll c1700tllr (by decide +kernel) c1700tlll_closed c1700tllr_closed
theorem c1700tlrl_closed : every (GhostNGram.checkLocal c1700M c1700S 3) c1700tlrl.values = true := by
  decide +kernel
theorem c1700tlrr_closed : every (GhostNGram.checkLocal c1700M c1700S 3) c1700tlrr.values = true := by
  decide +kernel
theorem c1700tlr_closed : every (GhostNGram.checkLocal c1700M c1700S 3) c1700tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 815524618766125) c1700tlrl c1700tlrr (by decide +kernel) c1700tlrl_closed c1700tlrr_closed
theorem c1700tl_closed : every (GhostNGram.checkLocal c1700M c1700S 3) c1700tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 815526727596528) c1700tll c1700tlr (by decide +kernel) c1700tll_closed c1700tlr_closed
theorem c1700trll_closed : every (GhostNGram.checkLocal c1700M c1700S 3) c1700trll.values = true := by
  decide +kernel
theorem c1700trlr_closed : every (GhostNGram.checkLocal c1700M c1700S 3) c1700trlr.values = true := by
  decide +kernel
theorem c1700trl_closed : every (GhostNGram.checkLocal c1700M c1700S 3) c1700trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25484673367645) c1700trll c1700trlr (by decide +kernel) c1700trll_closed c1700trlr_closed
theorem c1700trrl_closed : every (GhostNGram.checkLocal c1700M c1700S 3) c1700trrl.values = true := by
  decide +kernel
theorem c1700trrr_closed : every (GhostNGram.checkLocal c1700M c1700S 3) c1700trrr.values = true := by
  decide +kernel
theorem c1700trr_closed : every (GhostNGram.checkLocal c1700M c1700S 3) c1700trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3288832552207491) c1700trrl c1700trrr (by decide +kernel) c1700trrl_closed c1700trrr_closed
theorem c1700tr_closed : every (GhostNGram.checkLocal c1700M c1700S 3) c1700tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23474801218) c1700trl c1700trr (by decide +kernel) c1700trl_closed c1700trr_closed
theorem c1700t_closed : every (GhostNGram.checkLocal c1700M c1700S 3) c1700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23474814161) c1700tl c1700tr (by decide +kernel) c1700tl_closed c1700tr_closed
noncomputable def c1700 : VerifiedNonhalting4 := ⟨c1700M,
  GhostNGram.check_neverHalts c1700M c1700S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1700t_closed)⟩
noncomputable def c1701M : Machine 4 := unpackMachine4 749021497
noncomputable def c1701tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x2dd75646318e82dd758c6318e82dd751e9918e8000b20007a8e02dd7500f4c8e82dd75d32318e8000b2d33588b8000b2647588b8015670000018000000000001805d527000001802dd750000048c000b28c7588b8
noncomputable def c1701tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xb7d323ac2d000b76463ac2d2dd750007a625000050007ac2d000b71e99ac2d0000000f58715baea900003d1d0000066b0e71500000d61ce281000001eb0e281000008eb0e715000ab00003d1d
noncomputable def c1701tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 12929) c1701tll c1701tlr
noncomputable def c1701trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x50000058e0000566b0e93a000056475875d016eb8c631d5500005d335875d000058c75875d016eb1e991d55016ebd3231d550000500f51bc90000566b11bc9000058eb11bc9016eb00f4cd55016eb64631d55
noncomputable def c1701trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x16eb8c63aae3016eb00003aeb016eb1e99aae3016ebd323aae3016eb6463aae3000b70007a5c6baea900000383000b7647585c60000500f5893a000b7d33585c6000b78c7585c6000ab00000383
noncomputable def c1701tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23868795194) c1701trl c1701trr
noncomputable def c1701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 788334357549) c1701tl c1701tr
noncomputable def c1701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 4 5 0x8c63a6463ad323a1e99a0007a8c75864758d335800f588c63164631d32311e9918eb0e66b0e00f4c0000300000), (unpackWindows 7 4 5 0xb72dd75016eb000abbaea90000500000), c1701t⟩
theorem c1701tll_closed : every (GhostNGram.checkLocal c1701M c1701S 3) c1701tll.values = true := by
  decide +kernel
theorem c1701tlr_closed : every (GhostNGram.checkLocal c1701M c1701S 3) c1701tlr.values = true := by
  decide +kernel
theorem c1701tl_closed : every (GhostNGram.checkLocal c1701M c1701S 3) c1701tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 12929) c1701tll c1701tlr (by decide +kernel) c1701tll_closed c1701tlr_closed
theorem c1701trl_closed : every (GhostNGram.checkLocal c1701M c1701S 3) c1701trl.values = true := by
  decide +kernel
theorem c1701trr_closed : every (GhostNGram.checkLocal c1701M c1701S 3) c1701trr.values = true := by
  decide +kernel
theorem c1701tr_closed : every (GhostNGram.checkLocal c1701M c1701S 3) c1701tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23868795194) c1701trl c1701trr (by decide +kernel) c1701trl_closed c1701trr_closed
theorem c1701t_closed : every (GhostNGram.checkLocal c1701M c1701S 3) c1701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 788334357549) c1701tl c1701tr (by decide +kernel) c1701tl_closed c1701tr_closed
noncomputable def c1701 : VerifiedNonhalting4 := ⟨c1701M,
  GhostNGram.check_neverHalts c1701M c1701S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1701t_closed)⟩
noncomputable def c1702M : Machine 4 := unpackMachine4 749021557
noncomputable def c1702tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccf3f03cff0f3f3f0fc3c3fcf0fffc0cf3030cc3f330330c00030300c3f030ff0c3ff30
noncomputable def c1702tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff0343c0d3f037f00d0c034f00d030343cf1003c430f1ffff3f0fcff3f3f3fc000c4000d
noncomputable def c1702tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261948) c1702tll c1702tlr
noncomputable def c1702trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0f830020f008ffcd3cf37f3cdfff34fccd3c337f0cd3fc34f30dfcc343f0dffc37fccd
noncomputable def c1702trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcffcf3fcfcfff33fccccff33fc3cffc33fc0ccfc333fcf83c3e3f0f8f33e3c0ccf333
noncomputable def c1702tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1702trl c1702trr
noncomputable def c1702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1702tl c1702tr
noncomputable def c1702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c1702t⟩
theorem c1702tll_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702tll.values = true := by
  decide +kernel
theorem c1702tlr_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702tlr.values = true := by
  decide +kernel
theorem c1702tl_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261948) c1702tll c1702tlr (by decide +kernel) c1702tll_closed c1702tlr_closed
theorem c1702trl_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702trl.values = true := by
  decide +kernel
theorem c1702trr_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702trr.values = true := by
  decide +kernel
theorem c1702tr_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1702trl c1702trr (by decide +kernel) c1702trl_closed c1702trr_closed
theorem c1702t_closed : every (GhostNGram.checkLocal c1702M c1702S 2) c1702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1702tl c1702tr (by decide +kernel) c1702tl_closed c1702tr_closed
noncomputable def c1702 : VerifiedNonhalting4 := ⟨c1702M,
  GhostNGram.check_neverHalts c1702M c1702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1702t_closed)⟩
noncomputable def c1703M : Machine 4 := unpackMachine4 749181217
noncomputable def c1703tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15a000f09400062ce281946400014340000f16715914c0000a06359000028100000000600ad48000180314c0000a040000003281
noncomputable def c1703tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x568000483946a00024a80028f1693a2ca2000e58ab2280003022ca2002ab2405900788d9298a0000c08002800068e
noncomputable def c1703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671583029) c1703tl c1703tr
noncomputable def c1703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf03c580018000), (unpackWindows 11 3 5 0x128d635900b22ca202b645318a6ac8a53140028000), c1703t⟩
theorem c1703tl_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703tl.values = true := by
  decide +kernel
theorem c1703tr_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703tr.values = true := by
  decide +kernel
theorem c1703t_closed : every (GhostNGram.checkLocal c1703M c1703S 2) c1703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671583029) c1703tl c1703tr (by decide +kernel) c1703tl_closed c1703tr_closed
noncomputable def c1703 : VerifiedNonhalting4 := ⟨c1703M,
  GhostNGram.check_neverHalts c1703M c1703S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1703t_closed)⟩
noncomputable def c1704M : Machine 4 := unpackMachine4 749341217
noncomputable def c1704tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1583941ec4ac60e507b1631801ca09400280728252b1801ca095ec600728250152000e4740004a0a28100003941455893800018000000000600a9380001800000000ca058c4800391d
noncomputable def c1704tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1520000e0d8c480003832b18000d9298c780726427b1e01c99098f6000364a015801c9909ec6000048e000a39418a8002800048e7b183941ec58f60e507b163180001238ac78072642
noncomputable def c1704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702432671665) c1704tl c1704tr
noncomputable def c1704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xe439400018000), (unpackWindows 12 3 5 0x7b1ec63cac7b1ec7b18c630ac600ac631202a40028000), c1704t⟩
theorem c1704tl_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704tl.values = true := by
  decide +kernel
theorem c1704tr_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704tr.values = true := by
  decide +kernel
theorem c1704t_closed : every (GhostNGram.checkLocal c1704M c1704S 2) c1704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702432671665) c1704tl c1704tr (by decide +kernel) c1704tl_closed c1704tr_closed
noncomputable def c1704 : VerifiedNonhalting4 := ⟨c1704M,
  GhostNGram.check_neverHalts c1704M c1704S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1704t_closed)⟩
noncomputable def c1705M : Machine 4 := unpackMachine4 3309501217
noncomputable def c1705tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1cd40a0734700002810000000ca07f44800018000000000600a6480001802b520000600b4b80039f0
noncomputable def c1705tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfe68002bee4002807cd352e68002bee40568003e2500003e6a0568e2807cc99714c000f8969fa0003e25
noncomputable def c1705tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3523752232205) c1705tll c1705tlr
noncomputable def c1705tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x16801f2faff9a000070f2e68000dd3e9fa0000483714c000120c05680004832e680001c3e9fc8003a72000a3e6a909c5c8003a72000a0001a380028e7ccd1016801cf9768e28000302cd3e00028a805c8073a72
noncomputable def c1705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3526034443473) c1705tl c1705tr
noncomputable def c1705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x7c1f3401cc0018000), (unpackWindows 14 3 5 0x334fd3f9717202e69fa7f342e6802d334700ad714d47140028000), c1705t⟩
theorem c1705tll_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tll.values = true := by
  decide +kernel
theorem c1705tlr_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tlr.values = true := by
  decide +kernel
theorem c1705tl_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3523752232205) c1705tll c1705tlr (by decide +kernel) c1705tll_closed c1705tlr_closed
theorem c1705tr_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705tr.values = true := by
  decide +kernel
theorem c1705t_closed : every (GhostNGram.checkLocal c1705M c1705S 2) c1705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3526034443473) c1705tl c1705tr (by decide +kernel) c1705tl_closed c1705tr_closed
noncomputable def c1705 : VerifiedNonhalting4 := ⟨c1705M,
  GhostNGram.check_neverHalts c1705M c1705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1705t_closed)⟩
noncomputable def c1706M : Machine 4 := unpackMachine4 5869501217
noncomputable def c1706tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c59854000000328100018b30a060a3800018000000000600a938000180528e0000600b0980037e0
noncomputable def c1706tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x56e001e36a77050078da92d6001e36a40028078b258294000f076b050003c1ddc14000f076b050078da9
noncomputable def c1706tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682811421) c1706tll c1706tlr
noncomputable def c1706tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x16001e276e1b8000050f2d60000d4feb05000050f82940000e0f705000038356e0000143c05a806f862ac36000e18b70d8003862000a3c5a0c80028df8ac1016001bf134002800048e82b6000e1880548000383
noncomputable def c1706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2317135351209) c1706tl c1706tr
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x781e2c01bc0018000), (unpackWindows 14 3 5 0x370dd61b82b602d61b82b702d6002c3705560a829402a40028000), c1706t⟩
theorem c1706tll_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706tll.values = true := by
  decide +kernel
theorem c1706tlr_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706tlr.values = true := by
  decide +kernel
theorem c1706tl_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682811421) c1706tll c1706tlr (by decide +kernel) c1706tll_closed c1706tlr_closed
theorem c1706tr_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706tr.values = true := by
  decide +kernel
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 2) c1706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2317135351209) c1706tl c1706tr (by decide +kernel) c1706tl_closed c1706tr_closed
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 9709501217
noncomputable def c1707tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x58006fc4d016a01aab040028df8ac12d6a002ab06b5d0003c1d000a01e2c96b5a800aac100003c59854000000328100018b30a06ba3800018000000000600a9380001802c26000df800548003c1d
noncomputable def c1707tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5800789dbad74000143cb58000353fad740000e0c05a806f86201520000e0eb58000050f000a3c5a0cab5a8000d2a2d6a000f4aab5a8078ae9ad6a002aba4b5a8078ae9000a000123ab5a8003862
noncomputable def c1707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780207696617) c1707tl c1707tr
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x781e2c01bc0018000), (unpackWindows 8 3 5 0xad755ad4b5a80b5016002a40028000), c1707t⟩
theorem c1707tl_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707tl.values = true := by
  decide +kernel
theorem c1707tr_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707tr.values = true := by
  decide +kernel
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 2) c1707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780207696617) c1707tl c1707tr (by decide +kernel) c1707tl_closed c1707tr_closed
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
noncomputable def c1708M : Machine 4 := unpackMachine4 12269501217
noncomputable def c1708tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3c333f0fc3c3ff30cc3c33cf0fccc3fc30cccc3f030000c33030cf0c33f30
noncomputable def c1708tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcccd3f334c0cd0cc343f0d3c3343f31003c40031cffc3fff00ccc40c0d
noncomputable def c1708tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c1708tll c1708tlr
noncomputable def c1708trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0333c0cc303e3cf08ffc20f0f83c023c308ffcd3cf34cfcd0c008fcc2
noncomputable def c1708trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3cff3f3fc0cff0c3fcf0ff333cff33f003cf3333f0ccc33333ccfcc0f
noncomputable def c1708tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52275) c1708trl c1708trr
noncomputable def c1708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1708tl c1708tr
noncomputable def c1708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c1708t⟩
theorem c1708tll_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708tll.values = true := by
  decide +kernel
theorem c1708tlr_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708tlr.values = true := by
  decide +kernel
theorem c1708tl_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c1708tll c1708tlr (by decide +kernel) c1708tll_closed c1708tlr_closed
theorem c1708trl_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708trl.values = true := by
  decide +kernel
theorem c1708trr_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708trr.values = true := by
  decide +kernel
theorem c1708tr_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52275) c1708trl c1708trr (by decide +kernel) c1708trl_closed c1708trr_closed
theorem c1708t_closed : every (GhostNGram.checkLocal c1708M c1708S 2) c1708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1708tl c1708tr (by decide +kernel) c1708tl_closed c1708tr_closed
noncomputable def c1708 : VerifiedNonhalting4 := ⟨c1708M,
  GhostNGram.check_neverHalts c1708M c1708S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1708t_closed)⟩
noncomputable def c1709M : Machine 4 := unpackMachine4 16109501217
noncomputable def c1709tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf9a815a3ca01f326400000032810001cd40a07347800050dcd2e0000600b4b80039f000000000600a6480001802b5200006033478000281
noncomputable def c1709tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x172057b344b9c807ccd1ce7201f33440028e7ccd1ce68002bcf405c807ccd1015a000f894002807cd352e68002bcf5e5c807ccd1
noncomputable def c1709tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2083864460837) c1709tll c1709tlr
noncomputable def c1709trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2e72000e9c8002800068e000a3e6a909e5c8003a72ce68000f97405a0073e5d2e72057b34739c815ecd12e68000f9768f28000302
noncomputable def c1709trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16801f2faf39a000078fce680002eacb9a00037cf794c000120c0568000483017201ce9c8b9c800aa7ace72002a9e8b9a000078f
noncomputable def c1709tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3546703477362) c1709trl c1709trr
noncomputable def c1709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2086416018641) c1709tl c1709tr
noncomputable def c1709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3e0f9a00e600280018000), (unpackWindows 13 3 5 0x67392e72f2e405ce7342e6802d334780ad794d47940028000), c1709t⟩
theorem c1709tll_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709tll.values = true := by
  decide +kernel
theorem c1709tlr_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709tlr.values = true := by
  decide +kernel
theorem c1709tl_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2083864460837) c1709tll c1709tlr (by decide +kernel) c1709tll_closed c1709tlr_closed
theorem c1709trl_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709trl.values = true := by
  decide +kernel
theorem c1709trr_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709trr.values = true := by
  decide +kernel
theorem c1709tr_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3546703477362) c1709trl c1709trr (by decide +kernel) c1709trl_closed c1709trr_closed
theorem c1709t_closed : every (GhostNGram.checkLocal c1709M c1709S 2) c1709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2086416018641) c1709tl c1709tr (by decide +kernel) c1709tl_closed c1709tr_closed
noncomputable def c1709 : VerifiedNonhalting4 := ⟨c1709M,
  GhostNGram.check_neverHalts c1709M c1709S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1709t_closed)⟩
noncomputable def c1710M : Machine 4 := unpackMachine4 17389501217
noncomputable def c1710tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x548003c1d0000000ca0400062cc28100003c59854b0980037e000000000600a9380001805a4e0000602b0980037e0
noncomputable def c1710tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5ae2daac1016a37e2b04b5a8df8ac1ad6a37e2b06b580f16d2d000a01e2c96b058078b252d603c5b4b40028df8ac1
noncomputable def c1710tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2247475870749) c1710tll c1710tlr
noncomputable def c1710trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb5a806f862ac1600012380028f16832016a01be18ab58006fc4dad6b8b6ab04058006fc4d2d6001bf134002800048e
noncomputable def c1710trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad6001e276eb5800035bf016001e276e0b480003832d6a3c5a1aab5a8f1686a01520000e0cb5800035bf
noncomputable def c1710tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979231365218) c1710trl c1710trr
noncomputable def c1710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780311308993) c1710tl c1710tr
noncomputable def c1710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x781e2c01bc0018000), (unpackWindows 11 3 5 0x15ad4b5a80b5ad605ac0058560b82d202a40028000), c1710t⟩
theorem c1710tll_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710tll.values = true := by
  decide +kernel
theorem c1710tlr_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710tlr.values = true := by
  decide +kernel
theorem c1710tl_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2247475870749) c1710tll c1710tlr (by decide +kernel) c1710tll_closed c1710tlr_closed
theorem c1710trl_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710trl.values = true := by
  decide +kernel
theorem c1710trr_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710trr.values = true := by
  decide +kernel
theorem c1710tr_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979231365218) c1710trl c1710trr (by decide +kernel) c1710trl_closed c1710trr_closed
theorem c1710t_closed : every (GhostNGram.checkLocal c1710M c1710S 2) c1710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780311308993) c1710tl c1710tr (by decide +kernel) c1710tl_closed c1710tr_closed
noncomputable def c1710 : VerifiedNonhalting4 := ⟨c1710M,
  GhostNGram.check_neverHalts c1710M c1710S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1710t_closed)⟩
noncomputable def c1711M : Machine 4 := unpackMachine4 18669501217
noncomputable def c1711tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x548003c1d0000000ca0400062cc28100003c59854b0980037e000000000600a9380001805ace0000602b0980037e0
noncomputable def c1711tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5ae35aac1016a37e2b04b5a8df8ac1ad6a37e2b06b580f1ad2d000a01e2c96b058078d2d2d603c6b4b40028df8ac1
noncomputable def c1711tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2247744306205) c1711tll c1711tlr
noncomputable def c1711trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b5a806f862000a3c5a0c805a806f8622d6a01be18ab58006fc4dad6b8d6ab04058006fc4d2d6001bf134002800048e
noncomputable def c1711trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad6001e27aeb5800035bf016001e276eb05800058fad6a3c6a1a8054800038382d60000e0cb5800035bf
noncomputable def c1711tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780223490154) c1711trl c1711trr
noncomputable def c1711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780311833281) c1711tl c1711tr
noncomputable def c1711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x78d00781e2c01bc0018000), (unpackWindows 11 3 5 0x15ad4b5a80b5ad605ac0058560b82d602a40028000), c1711t⟩
theorem c1711tll_closed : every (GhostNGram.checkLocal c1711M c1711S 2) c1711tll.values = true := by
  decide +kernel
theorem c1711tlr_closed : every (GhostNGram.checkLocal c1711M c1711S 2) c1711tlr.values = true := by
  decide +kernel
theorem c1711tl_closed : every (GhostNGram.checkLocal c1711M c1711S 2) c1711tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2247744306205) c1711tll c1711tlr (by decide +kernel) c1711tll_closed c1711tlr_closed
theorem c1711trl_closed : every (GhostNGram.checkLocal c1711M c1711S 2) c1711trl.values = true := by
  decide +kernel
theorem c1711trr_closed : every (GhostNGram.checkLocal c1711M c1711S 2) c1711trr.values = true := by
  decide +kernel
theorem c1711tr_closed : every (GhostNGram.checkLocal c1711M c1711S 2) c1711tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780223490154) c1711trl c1711trr (by decide +kernel) c1711trl_closed c1711trr_closed
theorem c1711t_closed : every (GhostNGram.checkLocal c1711M c1711S 2) c1711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780311833281) c1711tl c1711tr (by decide +kernel) c1711tl_closed c1711tr_closed
noncomputable def c1711 : VerifiedNonhalting4 := ⟨c1711M,
  GhostNGram.check_neverHalts c1711M c1711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1711t_closed)⟩
noncomputable def c1712M : Machine 4 := unpackMachine4 23789501217
noncomputable def c1712tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3c333f0fc3c3ff30cc3c33cf0fccc3fc30cccc3f030000c33030cf0c33f30
noncomputable def c1712tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcccd3f334c0cd0cc343f0d3c3343f31003c40031cffc3fff00ccc40c0d
noncomputable def c1712tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c1712tll c1712tlr
noncomputable def c1712trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0333c0cc303e3cf08ffc20f0f83c023c308ffcd3cf34cfcd0c008fcc2
noncomputable def c1712trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3fff3fffc0fff0cffcf3ff33fcff33f00fcf3333f0ccc33333ccfcc3f
noncomputable def c1712tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52275) c1712trl c1712trr
noncomputable def c1712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1712tl c1712tr
noncomputable def c1712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c1712t⟩
theorem c1712tll_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712tll.values = true := by
  decide +kernel
theorem c1712tlr_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712tlr.values = true := by
  decide +kernel
theorem c1712tl_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c1712tll c1712tlr (by decide +kernel) c1712tll_closed c1712tlr_closed
theorem c1712trl_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712trl.values = true := by
  decide +kernel
theorem c1712trr_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712trr.values = true := by
  decide +kernel
theorem c1712tr_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52275) c1712trl c1712trr (by decide +kernel) c1712trl_closed c1712trr_closed
theorem c1712t_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1712tl c1712tr (by decide +kernel) c1712tl_closed c1712tr_closed
noncomputable def c1712 : VerifiedNonhalting4 := ⟨c1712M,
  GhostNGram.check_neverHalts c1712M c1712S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1712t_closed)⟩
noncomputable def c1713M : Machine 4 := unpackMachine4 749821237
noncomputable def c1713tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c40c0d00033f3f0fffc00031fc3c3f330ffcc00c30000c3f030ff0c3fcf0
noncomputable def c1713tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3333fcccf0330c0f83c3e3f0ccffcd0c008fccd0fc34f0cd3cf343c02
noncomputable def c1713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c1713tl c1713tr
noncomputable def c1713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1713t⟩
theorem c1713tl_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713tl.values = true := by
  decide +kernel
theorem c1713tr_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713tr.values = true := by
  decide +kernel
theorem c1713t_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c1713tl c1713tr (by decide +kernel) c1713tl_closed c1713tr_closed
noncomputable def c1713 : VerifiedNonhalting4 := ⟨c1713M,
  GhostNGram.check_neverHalts c1713M c1713S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1713t_closed)⟩
noncomputable def c1714M : Machine 4 := unpackMachine4 749821257
noncomputable def c1714tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x183b419318c65a9062c031801c19318c6007064c00016a418500065a9062c00000000600a9380001809a4e00006000c65a9062c
noncomputable def c1714tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x65a8e5b164d2000ec740028076a25632601da8940000ed471563183b41930000000328100016a38a040548003b1d
noncomputable def c1714tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53165753932) c1714tll c1714tlr
noncomputable def c1714trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18c60ed474d031801da7058c600769c103183b51d340c60ed49c163196a396c58c600039c100183b527058c60ed49c1
noncomputable def c1714trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x19348000383632601da1498c9800385a01520000e0d8c58ed483a632600012380028ed483a03163b520e80c98076852
noncomputable def c1714tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089806) c1714trl c1714trr
noncomputable def c1714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53245175217) c1714tl c1714tr
noncomputable def c1714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xec3b500018000), (unpackWindows 8 3 5 0x6326c6300c6000c64d202a40028000), c1714t⟩
theorem c1714tll_closed : every (GhostNGram.checkLocal c1714M c1714S 2) c1714tll.values = true := by
  decide +kernel
theorem c1714tlr_closed : every (GhostNGram.checkLocal c1714M c1714S 2) c1714tlr.values = true := by
  decide +kernel
theorem c1714tl_closed : every (GhostNGram.checkLocal c1714M c1714S 2) c1714tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53165753932) c1714tll c1714tlr (by decide +kernel) c1714tll_closed c1714tlr_closed
theorem c1714trl_closed : every (GhostNGram.checkLocal c1714M c1714S 2) c1714trl.values = true := by
  decide +kernel
theorem c1714trr_closed : every (GhostNGram.checkLocal c1714M c1714S 2) c1714trr.values = true := by
  decide +kernel
theorem c1714tr_closed : every (GhostNGram.checkLocal c1714M c1714S 2) c1714tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089806) c1714trl c1714trr (by decide +kernel) c1714trl_closed c1714trr_closed
theorem c1714t_closed : every (GhostNGram.checkLocal c1714M c1714S 2) c1714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53245175217) c1714tl c1714tr (by decide +kernel) c1714tl_closed c1714tr_closed
noncomputable def c1714 : VerifiedNonhalting4 := ⟨c1714M,
  GhostNGram.check_neverHalts c1714M c1714S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1714t_closed)⟩
noncomputable def c1715M : Machine 4 := unpackMachine4 749821277
noncomputable def c1715tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3034330d000c7fff00003000f1ff3c3ff30fc3c3fc30000c3f030fccc3f3f0
noncomputable def c1715tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccccff333c0cc303e0f0f8fc330300800020c008f3cd3c334fccd3ff343c02
noncomputable def c1715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c1715tl c1715tr
noncomputable def c1715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1715t⟩
theorem c1715tl_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715tl.values = true := by
  decide +kernel
theorem c1715tr_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715tr.values = true := by
  decide +kernel
theorem c1715t_closed : every (GhostNGram.checkLocal c1715M c1715S 2) c1715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c1715tl c1715tr (by decide +kernel) c1715tl_closed c1715tr_closed
noncomputable def c1715 : VerifiedNonhalting4 := ⟨c1715M,
  GhostNGram.check_neverHalts c1715M c1715S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1715t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
