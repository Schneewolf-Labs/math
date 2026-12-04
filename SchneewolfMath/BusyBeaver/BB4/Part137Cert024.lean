import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c1806M : Machine 4 := unpackMachine4 16677347297
noncomputable def c1806tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe73800038269ce0000e080778003b2d000e01c6d540000e31b5501ea000e36000a80718d800000000600ef580001803cd6000d1100000003201
noncomputable def c1806tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9ad00001a3c0038076abe01e601c57180038e319da01de000163800380037925a1a0000e080000064382000118d8e080000e36a9e
noncomputable def c1806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1156285727618) c1806tl c1806tr
noncomputable def c1806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x7980ef5a1a79ae6b421a769ce739c0038000), c1806t⟩
theorem c1806tl_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tl.values = true := by
  decide +kernel
theorem c1806tr_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806tr.values = true := by
  decide +kernel
theorem c1806t_closed : every (GhostNGram.checkLocal c1806M c1806S 2) c1806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1156285727618) c1806tl c1806tr (by decide +kernel) c1806tl_closed c1806tr_closed
noncomputable def c1806 : VerifiedNonhalting4 := ⟨c1806M,
  GhostNGram.check_neverHalts c1806M c1806S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1806t_closed)⟩
noncomputable def c1807M : Machine 4 := unpackMachine4 20517347297
noncomputable def c1807tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7b80039e03d56000d130f5581af44c3d56d6bd130f5581ad7a000000000600f1580001803d560035e80f55b5ad7a0
noncomputable def c1807tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe01cf17407a81afc2d01ead6bf0b4000000320101eed6be78000b80739e0002ed7ce7800788003c2d
noncomputable def c1807tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33153546720) c1807tll c1807tlr
noncomputable def c1807trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x38078bc6000e000e2480000e78b9e0000f9e2e780004e78382000039cf1740003e73c5d00000190e08078800058e
noncomputable def c1807trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaad0d6b5afeab4000d6bfaad006b5afc003be73ae201ead7cd738003b5f8bd6000e39ceb8aab4000068f
noncomputable def c1807tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32883815886) c1807trl c1807trr
noncomputable def c1807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 996097117) c1807tl c1807tr
noncomputable def c1807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf9cc739b5f300e6d6bc0d7b5ad035a00340018000), (unpackWindows 5 3 5 0xf501e27aac0038000), c1807t⟩
theorem c1807tll_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807tll.values = true := by
  decide +kernel
theorem c1807tlr_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807tlr.values = true := by
  decide +kernel
theorem c1807tl_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33153546720) c1807tll c1807tlr (by decide +kernel) c1807tll_closed c1807tlr_closed
theorem c1807trl_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807trl.values = true := by
  decide +kernel
theorem c1807trr_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807trr.values = true := by
  decide +kernel
theorem c1807tr_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32883815886) c1807trl c1807trr (by decide +kernel) c1807trl_closed c1807trr_closed
theorem c1807t_closed : every (GhostNGram.checkLocal c1807M c1807S 2) c1807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 996097117) c1807tl c1807tr (by decide +kernel) c1807tl_closed c1807tr_closed
noncomputable def c1807 : VerifiedNonhalting4 := ⟨c1807M,
  GhostNGram.check_neverHalts c1807M c1807S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1807t_closed)⟩
noncomputable def c1808M : Machine 4 := unpackMachine4 21797347297
noncomputable def c1808tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f206c6ba0f7581b14543dd6d6c515007c8003ae83dfa06b62e0f7eb5ad8b800000000600f3580001803dfa00362e0f758003454
noncomputable def c1808tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3ad75940798003d2d000e01d7594003b635d653dd60035c84f7581ad721003201d6ba000cb635ae80000000c804f75b5ad721
noncomputable def c1808tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33476516584) c1808tll c1808tlr
noncomputable def c1808trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1eed6bbab80000ebac9e00011aeb27807b81aeeae00015ae8e08079800058e01ee06c75d407bb5b1d7500000190e080038003992
noncomputable def c1808trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2eb435ad6c7bad00001a3eeb4000d6c7bad006b5b1c0038eb5bea01ee01d575807bb6355d6000ed8eb378003c6b5bea
noncomputable def c1808tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940027086) c1808trl c1808trr
noncomputable def c1808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74145125) c1808tl c1808tr
noncomputable def c1808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x11ad475ab63500ead6c40d8b5ad035a00340018000), (unpackWindows 5 3 5 0xf701e67bac0038000), c1808t⟩
theorem c1808tll_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808tll.values = true := by
  decide +kernel
theorem c1808tlr_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808tlr.values = true := by
  decide +kernel
theorem c1808tl_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33476516584) c1808tll c1808tlr (by decide +kernel) c1808tll_closed c1808tlr_closed
theorem c1808trl_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808trl.values = true := by
  decide +kernel
theorem c1808trr_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808trr.values = true := by
  decide +kernel
theorem c1808tr_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940027086) c1808trl c1808trr (by decide +kernel) c1808trl_closed c1808trr_closed
theorem c1808t_closed : every (GhostNGram.checkLocal c1808M c1808S 2) c1808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74145125) c1808tl c1808tr (by decide +kernel) c1808tl_closed c1808tr_closed
noncomputable def c1808 : VerifiedNonhalting4 := ⟨c1808M,
  GhostNGram.check_neverHalts c1808M c1808S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1808t_closed)⟩
noncomputable def c1809M : Machine 4 := unpackMachine4 23077347297
noncomputable def c1809tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xd59003f5e2786feef881f9eefedc07e7dbfb70ad9003f5e27ac00f26cc75003c9b274c0003000000000c00d240003001d50036d007e5bbfb70
noncomputable def c1809tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x31d7dbf2ec9eb003cbd27afbbf2ecc75eefcbb27afdbf2ec00fbfbbec27adbbf2ec9e10fdbe231a43f6f8800f0dbbe431d5bbf2ec
noncomputable def c1809tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 213255122824) c1809tlll c1809tllr
noncomputable def c1809tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x3bbd63dae7003793400000c4011cd0034094001bbd63dd59eefefe2b67dbfbf8ad96efefe3565bbfbf8ad9eefefe3567dbfbf8
noncomputable def c1809tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x7c7bbdca51f1f6f729759fbbfe85ae7f6ffa1759fdbfe859eb0fd89971d43f62650070db91567aefee265c75bfb8996b9fbbfe85
noncomputable def c1809tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 230250569293) c1809tlrl c1809tlrr
noncomputable def c1809tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 214010229492) c1809tll c1809tlr
noncomputable def c1809trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x7eefc56801fdbf15ad670004cb801c3415360076efc568001b90f1e000eec3c7873400090e0000c41c08002f58702007003344ab9c00132e
noncomputable def c1809trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x7c43f75be007bdce71b59fd8a1ae1f10dbd6f87c6fef5beae7ee286bb59fb8a1aec750de667a7aeff999ec75bfe667ab9fd8a1ae
noncomputable def c1809trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 170393049502) c1809trll c1809trlr
noncomputable def c1809trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x2b9c36ebded670dbaf7b1d7dde7ca1f1ee2a7587c7d8a9d69ebef79f2b1d7bde7cac7500b9f2a7adbde7cac756f79f2a7afdde7ca
noncomputable def c1809trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 11 0x2bc83f77bfd720fddeff5c836f7bfaf2bfbdeff5cafef7bfaf20002c3f5c8000b0fd67bfbaf7ab9c3f6bded670fdaf7abc836f7bf
noncomputable def c1809trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 187351100382) c1809trrl c1809trrr
noncomputable def c1809tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 170389596106) c1809trl c1809trr
noncomputable def c1809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 520023269) c1809tl c1809tr
noncomputable def c1809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 2 6 0xfdbfbf6feef6ef0db003000), (unpackWindows 8 2 6 0xc751f19ebd67ae71cd007000), c1809t⟩
theorem c1809tlll_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tlll.values = true := by
  decide +kernel
theorem c1809tllr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tllr.values = true := by
  decide +kernel
theorem c1809tll_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 213255122824) c1809tlll c1809tllr (by decide +kernel) c1809tlll_closed c1809tllr_closed
theorem c1809tlrl_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tlrl.values = true := by
  decide +kernel
theorem c1809tlrr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tlrr.values = true := by
  decide +kernel
theorem c1809tlr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 230250569293) c1809tlrl c1809tlrr (by decide +kernel) c1809tlrl_closed c1809tlrr_closed
theorem c1809tl_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 214010229492) c1809tll c1809tlr (by decide +kernel) c1809tll_closed c1809tlr_closed
theorem c1809trll_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809trll.values = true := by
  decide +kernel
theorem c1809trlr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809trlr.values = true := by
  decide +kernel
theorem c1809trl_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 170393049502) c1809trll c1809trlr (by decide +kernel) c1809trll_closed c1809trlr_closed
theorem c1809trrl_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809trrl.values = true := by
  decide +kernel
theorem c1809trrr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809trrr.values = true := by
  decide +kernel
theorem c1809trr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 187351100382) c1809trrl c1809trrr (by decide +kernel) c1809trrl_closed c1809trrr_closed
theorem c1809tr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 170389596106) c1809trl c1809trr (by decide +kernel) c1809trl_closed c1809trr_closed
theorem c1809t_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 520023269) c1809tl c1809tr (by decide +kernel) c1809tl_closed c1809tr_closed
noncomputable def c1809 : VerifiedNonhalting4 := ⟨c1809M,
  GhostNGram.check_neverHalts c1809M c1809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1809t_closed)⟩
noncomputable def c1810M : Machine 4 := unpackMachine4 7717347397
noncomputable def c1810tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3f00ffc033f03f3c3fcf03cfc3ff303c3c3fc30000c3f030fccc3f0f0
noncomputable def c1810tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc13c337f3ccfc333fcccfff33fc0cfcc33f00cfffc0300c0f033ff0c
noncomputable def c1810tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1810tll c1810tlr
noncomputable def c1810trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03e3f0f833f20c3c83cf20ffc8ffcd00cc80fcd0cf34f3cd0ff340f32
noncomputable def c1810trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30f3fc3cf00f3fff8000f3f03cf0fe3f3f83f3e3ccf80f3e3fcf8f3fe
noncomputable def c1810tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c1810trl c1810trr
noncomputable def c1810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c1810tl c1810tr
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1810t⟩
theorem c1810tll_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tll.values = true := by
  decide +kernel
theorem c1810tlr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tlr.values = true := by
  decide +kernel
theorem c1810tl_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1810tll c1810tlr (by decide +kernel) c1810tll_closed c1810tlr_closed
theorem c1810trl_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810trl.values = true := by
  decide +kernel
theorem c1810trr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810trr.values = true := by
  decide +kernel
theorem c1810tr_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c1810trl c1810trr (by decide +kernel) c1810trl_closed c1810trr_closed
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 2) c1810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c1810tl c1810tr (by decide +kernel) c1810tl_closed c1810tr_closed
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 20517347397
noncomputable def c1811tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfc03ff00cfc0fcf0ff3c0f3f0fc3c3ff303c3c3fc30000c3f030fccc00cf0
noncomputable def c1811tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc100f07f3cc0f333fcccfff33ff0c0c333fc0cfffc3f00cfcc33f0cc
noncomputable def c1811tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c1811tll c1811tlr
noncomputable def c1811trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0f8fc3e0cfc830f20f3c83ff200cc83fcd3ff34f3cd3f33433cd03f340f32
noncomputable def c1811trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33f3fcfcfc3f3fff8f03f00cfcf0fe3f3f83f3e3ccf80f3e3fcf8f3fe
noncomputable def c1811tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c1811trl c1811trr
noncomputable def c1811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1811tl c1811tr
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1811t⟩
theorem c1811tll_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811tll.values = true := by
  decide +kernel
theorem c1811tlr_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811tlr.values = true := by
  decide +kernel
theorem c1811tl_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c1811tll c1811tlr (by decide +kernel) c1811tll_closed c1811tlr_closed
theorem c1811trl_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811trl.values = true := by
  decide +kernel
theorem c1811trr_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811trr.values = true := by
  decide +kernel
theorem c1811tr_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c1811trl c1811trr (by decide +kernel) c1811trl_closed c1811trr_closed
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 2) c1811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1811tl c1811tr (by decide +kernel) c1811tl_closed c1811tr_closed
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 2597347497
noncomputable def c1812tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x39ce0000e09e73800038201de000ecb40038071b55000038c6d5400a80718d85a580000804f3580034c400000000600ef5800018001ea000e3600000003201
noncomputable def c1812tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe38c676a6b4800060f9ad200132c80038076abe01e601c571969c8000792000e000de4800046363824e5e0000e08000006438201de00016380000e36a9e
noncomputable def c1812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3501337871234) c1812tl c1812tr
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 11 3 5 0xb4e4079a72f01de79ae6b4e5e779ce739c0038000), c1812t⟩
theorem c1812tl_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tl.values = true := by
  decide +kernel
theorem c1812tr_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812tr.values = true := by
  decide +kernel
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 2) c1812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3501337871234) c1812tl c1812tr (by decide +kernel) c1812tl_closed c1812tr_closed
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 3877347497
noncomputable def c1813tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe73800038261ce0000e080778003b2d000e01c6d540000e31b5501ea000e36000a80718d800000000600ef580001803cd6000d3100000003201
noncomputable def c1813tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9ad2000183c0038076abe01e601c57180038e319da01de000163800380037925a580000e080000064382000118d8e080000e36a9e
noncomputable def c1813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1289429713794) c1813tl c1813tr
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x7980ef5a5879ae6b4a58761ce739c0038000), c1813t⟩
theorem c1813tl_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813tl.values = true := by
  decide +kernel
theorem c1813tr_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813tr.values = true := by
  decide +kernel
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 2) c1813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1289429713794) c1813tl c1813tr (by decide +kernel) c1813tl_closed c1813tr_closed
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
noncomputable def c1814M : Machine 4 := unpackMachine4 8997347497
noncomputable def c1814tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x17000739e0000f7001939e001eab631934cc01eab001934cc01eab031934cc000f7000039e001ebb0318c9b801ebb6318c9b801ebb0000c9b8000000000018001e2b0000018001ebb0018c9b801eab000034cc
noncomputable def c1814tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x703273c5d0000763273c5d0000700073c5d01eab6318c725000f100003c2d0000000e73c5d01eab0000c72501eab0018c72500017632739e0000f7631939e000017032739e0000000000320101eab0318c725
noncomputable def c1814tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1060908906976) c1814tll c1814tlr
noncomputable def c1814trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xf50318edae000f56318edae0000064e78b9e00007000038920000000e78b9e000f50018edae000001ce78382000009ce78382000f563193c6d000f500193c6d000f503193c6d0000000064382000f10000058e
noncomputable def c1814trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x3d5690318c64f3d5696318c64f3d5690000060f3d5690000c64f3d5690018c64f0000763278bd60000700e73ae2000f5632735ce000f5000735ce000f5032735ce0000703278bd60000764e73ae2
noncomputable def c1814tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 30065265606) c1814trl c1814trr
noncomputable def c1814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1692875869) c1814tl c1814tr
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 4 5 0x64e73632730327300e73631930319300193000736318c0318c0018c0000c0000300000), (unpackWindows 5 4 5 0xf5000f101eab0000700000), c1814t⟩
theorem c1814tll_closed : every (GhostNGram.checkLocal c1814M c1814S 3) c1814tll.values = true := by
  decide +kernel
theorem c1814tlr_closed : every (GhostNGram.checkLocal c1814M c1814S 3) c1814tlr.values = true := by
  decide +kernel
theorem c1814tl_closed : every (GhostNGram.checkLocal c1814M c1814S 3) c1814tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1060908906976) c1814tll c1814tlr (by decide +kernel) c1814tll_closed c1814tlr_closed
theorem c1814trl_closed : every (GhostNGram.checkLocal c1814M c1814S 3) c1814trl.values = true := by
  decide +kernel
theorem c1814trr_closed : every (GhostNGram.checkLocal c1814M c1814S 3) c1814trr.values = true := by
  decide +kernel
theorem c1814tr_closed : every (GhostNGram.checkLocal c1814M c1814S 3) c1814tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 30065265606) c1814trl c1814trr (by decide +kernel) c1814trl_closed c1814trr_closed
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 3) c1814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1692875869) c1814tl c1814tr (by decide +kernel) c1814tl_closed c1814tr_closed
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 10277347497
noncomputable def c1815tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ab783b3eb0aade39cfac2ab7ce73eb0aadfd9cfac2ab78003eb000000000600f158000180aade0003ac2ab78073eb0
noncomputable def c1815tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaade0ef7ac2ab7ce7deb0aadfd9f7ac2ab7807deb0aadf3ecfac2ab7f7b3eb0aade0077ac2ab78e7deb0
noncomputable def c1815tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2935492394672) c1815tllll c1815tlllr
noncomputable def c1815tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3d560ecd330f55ce734cc3d57d9cd330f5580734ccaadf3ef7ac2ab7f7bdeb03d56000d330f558e734cc
noncomputable def c1815tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3d560ef5330f55ce7d4cc3d57d9f5330f55807d4cc3d573ecd330f55f7b34cc3d560075330f558e7d4cc
noncomputable def c1815tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1053759845580) c1815tllrl c1815tllrr
noncomputable def c1815tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2935492435632) c1815tlll c1815tllr
noncomputable def c1815tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7b8fb39e0002f39ce78000bf6739e001ee0ece78000b80739e03d573ef5330f55f7bd4cc01ee000e78000b8e739e0
noncomputable def c1815tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3d763ef6780f5df67d9e03d760ef6780f5d8e7d9e001efdece780f5d801d9e03d7601f6780f5dce7d9e0
noncomputable def c1815tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33235352032) c1815tlrll c1815tlrlr
noncomputable def c1815tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3d57d9f70f4f558e7dc3d3d5739f70f4f55801dc3d3d77def6780000000320101e2000f0b4f55807dc3d
noncomputable def c1815tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1ea0ecf1b40004e73c5d000fd9cf1740038073c5d3d563ef70f4f55cfbdc3d3d57def70f40000e73c5d
noncomputable def c1815tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1053747305533) c1815tlrrl c1815tlrrr
noncomputable def c1815tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1055974480352) c1815tlrl c1815tlrr
noncomputable def c1815tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1053759886540) c1815tll c1815tlr
noncomputable def c1815trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf55800c7a6000e000e2480000e78b9e000139e2e780004e7838201eb3ecf1b407af7b3c6d00000190e08078800058e
noncomputable def c1815trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1ea0ee36b8f55cfac7a63d57deb1e98f5583ac7a63d5639b1e98f55ce6c7a63d57d9b1e98f558fac7a6
noncomputable def c1815trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1053743826854) c1815trlll c1815trllr
noncomputable def c1815trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1ea0ecd73807ace735ce01ebd9cd73807a80735ce01eb3ee36b807af7b8dae000e01e2f1807a8e735ce
noncomputable def c1815trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaad2000d93c003f673ae2aad2000183c0038e73ae201eb3ecd73807af7b35ce000fd9e2f58003ce73ae2
noncomputable def c1815trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32899806670) c1815trlrl c1815trlrr
noncomputable def c1815trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32899829166) c1815trll c1815trlr
noncomputable def c1815trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaad2007593eab4cfb364faad3decd93eab483b364faad239cd93eab4ce7364faad3d9cd93eab48fb364f
noncomputable def c1815trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaad200019deab4cfbd64faad3def593eab483bd64faad239f593eab4ce7d64faad3d9f593eab48fbd64f
noncomputable def c1815trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2934671136335) c1815trrll c1815trrlr
noncomputable def c1815trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaad3decd9deab48fb3677aad33ecd9deab4f673677aad201cd9deab48e73677aad339cd9deab483b3677
noncomputable def c1815trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaad3def59deab48fbd677aad33ef59deab4f67d677aad201f59deab48e7d677aad339f59deab483bd677
noncomputable def c1815trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2934670743159) c1815trrrl c1815trrrr
noncomputable def c1815trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2934670636663) c1815trrl c1815trrr
noncomputable def c1815tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2934671095375) c1815trl c1815trr
noncomputable def c1815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32899808365) c1815tl c1815tr
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0x1def67de8fbd077bd9f673e8e7d00fa0077bd9cfb31f660ecfb39ce731ce601cc0018000), (unpackWindows 5 3 5 0xf501e27aac0038000), c1815t⟩
theorem c1815tllll_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tllll.values = true := by
  decide +kernel
theorem c1815tlllr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tlllr.values = true := by
  decide +kernel
theorem c1815tlll_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2935492394672) c1815tllll c1815tlllr (by decide +kernel) c1815tllll_closed c1815tlllr_closed
theorem c1815tllrl_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tllrl.values = true := by
  decide +kernel
theorem c1815tllrr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tllrr.values = true := by
  decide +kernel
theorem c1815tllr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1053759845580) c1815tllrl c1815tllrr (by decide +kernel) c1815tllrl_closed c1815tllrr_closed
theorem c1815tll_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2935492435632) c1815tlll c1815tllr (by decide +kernel) c1815tlll_closed c1815tllr_closed
theorem c1815tlrll_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tlrll.values = true := by
  decide +kernel
theorem c1815tlrlr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tlrlr.values = true := by
  decide +kernel
theorem c1815tlrl_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33235352032) c1815tlrll c1815tlrlr (by decide +kernel) c1815tlrll_closed c1815tlrlr_closed
theorem c1815tlrrl_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tlrrl.values = true := by
  decide +kernel
theorem c1815tlrrr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tlrrr.values = true := by
  decide +kernel
theorem c1815tlrr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1053747305533) c1815tlrrl c1815tlrrr (by decide +kernel) c1815tlrrl_closed c1815tlrrr_closed
theorem c1815tlr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1055974480352) c1815tlrl c1815tlrr (by decide +kernel) c1815tlrl_closed c1815tlrr_closed
theorem c1815tl_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1053759886540) c1815tll c1815tlr (by decide +kernel) c1815tll_closed c1815tlr_closed
theorem c1815trlll_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815trlll.values = true := by
  decide +kernel
theorem c1815trllr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815trllr.values = true := by
  decide +kernel
theorem c1815trll_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1053743826854) c1815trlll c1815trllr (by decide +kernel) c1815trlll_closed c1815trllr_closed
theorem c1815trlrl_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815trlrl.values = true := by
  decide +kernel
theorem c1815trlrr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815trlrr.values = true := by
  decide +kernel
theorem c1815trlr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32899806670) c1815trlrl c1815trlrr (by decide +kernel) c1815trlrl_closed c1815trlrr_closed
theorem c1815trl_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32899829166) c1815trll c1815trlr (by decide +kernel) c1815trll_closed c1815trlr_closed
theorem c1815trrll_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815trrll.values = true := by
  decide +kernel
theorem c1815trrlr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815trrlr.values = true := by
  decide +kernel
theorem c1815trrl_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2934671136335) c1815trrll c1815trrlr (by decide +kernel) c1815trrll_closed c1815trrlr_closed
theorem c1815trrrl_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815trrrl.values = true := by
  decide +kernel
theorem c1815trrrr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815trrrr.values = true := by
  decide +kernel
theorem c1815trrr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2934670743159) c1815trrrl c1815trrrr (by decide +kernel) c1815trrrl_closed c1815trrrr_closed
theorem c1815trr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2934670636663) c1815trrl c1815trrr (by decide +kernel) c1815trrl_closed c1815trrr_closed
theorem c1815tr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2934671095375) c1815trl c1815trr (by decide +kernel) c1815trl_closed c1815trr_closed
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32899808365) c1815tl c1815tr (by decide +kernel) c1815tl_closed c1815tr_closed
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 14117347497
noncomputable def c1816tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x33ac37e360d670037d2379c00df48c690df8d83d2c0003000000000c00d24000300ccb0000c0075400db40
noncomputable def c1816tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0xd67fe3fe0359df8ff80de77e3fe007e7f8fb70ceb8ff8d831d400f36c1f97e3edc33dc00fd7c
noncomputable def c1816tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 213242602336) c1816tlll c1816tllr
noncomputable def c1816tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x1cd00340973dff8f3fc00000310071d7f8f3ec00f0dbbe4003e3eefb0c757e3cfb33ddf8f3fc
noncomputable def c1816tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0xc758ff62771d437d89dcf70df6274003bbd63ddf300348b77f400d22d0006ef58f401c36e455
noncomputable def c1816tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 231055872557) c1816tlrl c1816tlrr
noncomputable def c1816tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 238907096960) c1816tll c1816tlr
noncomputable def c1816trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 9 0x2f58702df3fe382b401e3eece50000c41c0b7cdf8e0ad1f17e372947c7f8dca5d737e382b75cff8e0ad
noncomputable def c1816trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0x1f18fbd6f801fbbf15a1f10dbd6f801c3415360070033448001b90f1e000eec3c7801dbbf15a
noncomputable def c1816trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 30937188622) c1816trll c1816trlr
noncomputable def c1816trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0xdf37d8af787c7f629d6d737d8af7b3de3827cec750d29f3b3dc34a7cec758e09f387c5f629d6
noncomputable def c1816trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 8 0xdf38ffde3f7cc37f78fd738ffde3f7f4000b0fdf3fd8af7b3dc34a7f6d730002c3f5cc37f78f
noncomputable def c1816trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 231122283486) c1816trrl c1816trrr
noncomputable def c1816tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 506935750) c1816trl c1816trr
noncomputable def c1816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 222772058269) c1816tl c1816tr
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 2 6 0x8ff8fbeef6effe37e30df0db003000), (unpackWindows 9 2 6 0xdfdcf7c75df3d731f11cd007000), c1816t⟩
theorem c1816tlll_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tlll.values = true := by
  decide +kernel
theorem c1816tllr_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tllr.values = true := by
  decide +kernel
theorem c1816tll_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 213242602336) c1816tlll c1816tllr (by decide +kernel) c1816tlll_closed c1816tllr_closed
theorem c1816tlrl_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tlrl.values = true := by
  decide +kernel
theorem c1816tlrr_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tlrr.values = true := by
  decide +kernel
theorem c1816tlr_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 231055872557) c1816tlrl c1816tlrr (by decide +kernel) c1816tlrl_closed c1816tlrr_closed
theorem c1816tl_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 238907096960) c1816tll c1816tlr (by decide +kernel) c1816tll_closed c1816tlr_closed
theorem c1816trll_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816trll.values = true := by
  decide +kernel
theorem c1816trlr_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816trlr.values = true := by
  decide +kernel
theorem c1816trl_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 30937188622) c1816trll c1816trlr (by decide +kernel) c1816trll_closed c1816trlr_closed
theorem c1816trrl_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816trrl.values = true := by
  decide +kernel
theorem c1816trrr_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816trrr.values = true := by
  decide +kernel
theorem c1816trr_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 231122283486) c1816trrl c1816trrr (by decide +kernel) c1816trrl_closed c1816trrr_closed
theorem c1816tr_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 506935750) c1816trl c1816trr (by decide +kernel) c1816trl_closed c1816trr_closed
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 1) c1816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 222772058269) c1816tl c1816tr (by decide +kernel) c1816tl_closed c1816tr_closed
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 15397347497
noncomputable def c1817tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x1d93400135c95c00764d000003257001d93400005c95c64d2614d75d75ca193498404d75d72864d2610175d75ca193498575d75d72864d2610004d75ca193498400004d72864d2610000175ca19349840000013100000000000000c0001d53400000030064d2610000005ca193498400175d728
noncomputable def c1817tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x1d97c04d75d7701d93510135d75dc000076c04d75d7701d93510005d75dc0764d4400135d77000765f0004d75dc001d97c00175d7701d93510000175dc000076c00000d7701d93510000135dc001d93535d75c95c00764d0135d7257001d93405d75c95c00764d5d75d7257000006c00035d770
noncomputable def c1817tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 8324677436295516) c1817tlll c1817tllr
noncomputable def c1817tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x1d93400135dc45000000000003100400075400000dc3500765f5d75d75dc000006d75d75d7700001db5d75d75dc193493c00000040100765f4d75d75dc000006d35d75d7700001db4d75d75dc001d97c05d75d77000001b0175d75dc000076c05d75d7701d93514d75d75dc0764d4575d75d770
noncomputable def c1817tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x1c00035dc6d64d24f4d75d7297593493d75d75ca5d64d24f0135d7297593493c00135ca5d64d24f0005d7297593493c05d75ca5d64d24f000013297593493c000000a4d64d24f000000297401d93535d75dc4500764d0135d7711401d93405d75dc4500764d5d75d7711593493c00005ca5d
noncomputable def c1817tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 8324677436300357) c1817tlrl c1817tlrr
noncomputable def c1817tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 532784028847560560) c1817tll c1817tlr
noncomputable def c1817trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x764d2575d75dc851d93490175d77214764d2535d75dc851d93490005d77214764d2400005dc851d93490004d77214764d2404d75dc850001d95d75d771f400076405d75dc7d0001d94d75d771f400001d75d75dc6d0000074d75d771b400000175d75dc6d0001d90135d771f4764d2400004dc85
noncomputable def c1817trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x76535d771f360001d90135dc7cd800076405d771f3600764d4d75dc449801d93404d77112600764d0175dc449801d93575d77112600764d0004dc449800000000d771b1e0000005d75dc6c78000754000000d0e0000000d75dc1c0800000175d770702000007000003544801d934001771126
noncomputable def c1817trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 3213058) c1817trll c1817trlr
noncomputable def c1817trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x76575d75cd5e0001d90175d7357800076535d75cd5e0001d90005d7357800001c000371b560001d90000d7357800076404d75cd5e1d93494d75ca84f8764d2404d72a13e1d93490175ca84f8764d2400132a13e1d934900000484f8764d2400002a13e1d93490005ca84f8764d2575d72a13e
noncomputable def c1817trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x764d2575d75cf5f1d93490175d73d7c764d2535d75cf5f1d93490005d73d7c764d2400005cf5f1d93490004d73d7c764d2404d75cf5f1d93490000003d7c00001d75d75d9721d93490000003c3c00001c05d75d9720000075d75dc6d9800001c00d75d9720000074d75d765c8764d2400004cf5f
noncomputable def c1817trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2007317814118) c1817trrl c1817trrr
noncomputable def c1817tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 130117602320182) c1817trl c1817trr
noncomputable def c1817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 225827949) c1817tl c1817tr
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 6 0x5d75d74d75d70175d70135d70035d70005d70004d70000d7000017000013000003000000), (unpackWindows 6 4 6 0x1d90001d500764d1d9349000007000000), c1817t⟩
theorem c1817tlll_closed : every (GhostNGram.checkLocal c1817M c1817S 3) c1817tlll.values = true := by
  decide +kernel
theorem c1817tllr_closed : every (GhostNGram.checkLocal c1817M c1817S 3) c1817tllr.values = true := by
  decide +kernel
theorem c1817tll_closed : every (GhostNGram.checkLocal c1817M c1817S 3) c1817tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8324677436295516) c1817tlll c1817tllr (by decide +kernel) c1817tlll_closed c1817tllr_closed
theorem c1817tlrl_closed : every (GhostNGram.checkLocal c1817M c1817S 3) c1817tlrl.values = true := by
  decide +kernel
theorem c1817tlrr_closed : every (GhostNGram.checkLocal c1817M c1817S 3) c1817tlrr.values = true := by
  decide +kernel
theorem c1817tlr_closed : every (GhostNGram.checkLocal c1817M c1817S 3) c1817tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8324677436300357) c1817tlrl c1817tlrr (by decide +kernel) c1817tlrl_closed c1817tlrr_closed
theorem c1817tl_closed : every (GhostNGram.checkLocal c1817M c1817S 3) c1817tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 532784028847560560) c1817tll c1817tlr (by decide +kernel) c1817tll_closed c1817tlr_closed
theorem c1817trll_closed : every (GhostNGram.checkLocal c1817M c1817S 3) c1817trll.values = true := by
  decide +kernel
theorem c1817trlr_closed : every (GhostNGram.checkLocal c1817M c1817S 3) c1817trlr.values = true := by
  decide +kernel
theorem c1817trl_closed : every (GhostNGram.checkLocal c1817M c1817S 3) c1817trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 3213058) c1817trll c1817trlr (by decide +kernel) c1817trll_closed c1817trlr_closed
theorem c1817trrl_closed : every (GhostNGram.checkLocal c1817M c1817S 3) c1817trrl.values = true := by
  decide +kernel
theorem c1817trrr_closed : every (GhostNGram.checkLocal c1817M c1817S 3) c1817trrr.values = true := by
  decide +kernel
theorem c1817trr_closed : every (GhostNGram.checkLocal c1817M c1817S 3) c1817trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2007317814118) c1817trrl c1817trrr (by decide +kernel) c1817trrl_closed c1817trrr_closed
theorem c1817tr_closed : every (GhostNGram.checkLocal c1817M c1817S 3) c1817tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 130117602320182) c1817trl c1817trr (by decide +kernel) c1817trl_closed c1817trr_closed
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 3) c1817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 225827949) c1817tl c1817tr (by decide +kernel) c1817tl_closed c1817tr_closed
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 16677347497
noncomputable def c1818tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xe73800038269ce0000e080778003b2d000e01c6d540000e31b5501ea000e36000a80718d800000000600ef580001803cd6000d3100000003201
noncomputable def c1818tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9ad20001a3c0038076abe01e601c57180038e319da01de000163800380037925a5a0000e080000064382000118d8e080000e36a9e
noncomputable def c1818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1293724681090) c1818tl c1818tr
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1c6201c40018000), (unpackWindows 10 3 5 0x7980ef5a5a79ae6b4a5a769ce739c0038000), c1818t⟩
theorem c1818tl_closed : every (GhostNGram.checkLocal c1818M c1818S 2) c1818tl.values = true := by
  decide +kernel
theorem c1818tr_closed : every (GhostNGram.checkLocal c1818M c1818S 2) c1818tr.values = true := by
  decide +kernel
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 2) c1818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1293724681090) c1818tl c1818tr (by decide +kernel) c1818tl_closed c1818tr_closed
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 20517347497
noncomputable def c1819tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x38073c5d000039cf17400b80739e00000000c8040788003c2d3d56006def0f5580034cc00000000600f1580001803d560035e9007b80039e0
noncomputable def c1819tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaade00037bc0038e73ae2aad20001a3eab78000db7000039e2e780038078bc6000139e0e08078800058e000e000e24807a80735ce
noncomputable def c1819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c1819tl c1819tr
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ce601cc0018000), (unpackWindows 5 3 5 0xf501e27aac0038000), c1819t⟩
theorem c1819tl_closed : every (GhostNGram.checkLocal c1819M c1819S 2) c1819tl.values = true := by
  decide +kernel
theorem c1819tr_closed : every (GhostNGram.checkLocal c1819M c1819S 2) c1819tr.values = true := by
  decide +kernel
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 2) c1819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c1819tl c1819tr (by decide +kernel) c1819tl_closed c1819tr_closed
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
