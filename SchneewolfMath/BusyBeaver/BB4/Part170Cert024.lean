import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c1882M : Machine 4 := unpackMachine4 22476877457
noncomputable def c1882tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16fad3e78005b80039e0016e053e78005bab4f9e02f2a053d330bcaab4f4cc00000000600ac380001802f2a000d330bcaeb4f4cc
noncomputable def c1882tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5e2b4fc55e552ad6b4f7954eb5ad3d0178053f157954800ad3d00013c44a07954800050d0158000f077954815ad3d
noncomputable def c1882tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1882tll c1882tlr
noncomputable def c1882trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3e78897000af9e39180560000383000039e225c002800060e000a01cf174002a9f3c5d000ba7cf1740028e78e46
noncomputable def c1882trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2e9f8bf30178a7ceb8c05e69f3ae3000aa7e2fcc0028078bb32f2a0569e9cbcaab5a7a72f2bad69e9c05e0073ae3
noncomputable def c1882tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 810272466855) c1882trl c1882trr
noncomputable def c1882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25345457237) c1882tl c1882tr
noncomputable def c1882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x35ad2b5a02b4f9e073c69f353e601cf5a7ab4f029e00280018000), (unpackWindows 5 3 5 0xbc2f2a02b00028000), c1882t⟩
theorem c1882tll_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tll.values = true := by
  decide +kernel
theorem c1882tlr_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tlr.values = true := by
  decide +kernel
theorem c1882tl_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1882tll c1882tlr (by decide +kernel) c1882tll_closed c1882tlr_closed
theorem c1882trl_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882trl.values = true := by
  decide +kernel
theorem c1882trr_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882trr.values = true := by
  decide +kernel
theorem c1882tr_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 810272466855) c1882trl c1882trr (by decide +kernel) c1882trl_closed c1882trr_closed
theorem c1882t_closed : every (GhostNGram.checkLocal c1882M c1882S 2) c1882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25345457237) c1882tl c1882tr (by decide +kernel) c1882tl_closed c1882tr_closed
noncomputable def c1882 : VerifiedNonhalting4 := ⟨c1882M,
  GhostNGram.check_neverHalts c1882M c1882S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1882t_closed)⟩
noncomputable def c1883M : Machine 4 := unpackMachine4 22476877477
noncomputable def c1883tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16b1b36361389c6cd4c4016a000e36269a80038d82e26000d31138980034c400000000600aa380001804a8e0000600b89c6cd4c4
noncomputable def c1883tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc4d366c6d540028071b55c4d201c6d54002d9b1b559a54000ec7405c46cdb4d0000000ca0400046cf2810154000ec7669c46cdb4d
noncomputable def c1883tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2652887636184) c1883tll c1883tlr
noncomputable def c1883trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2e2638d9a9e6950000383000038d9e5c0003636797000a38db0f8002b636c3ec4d2000143b1348e36c36c4d2d8db0d80550000383
noncomputable def c1883trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc4d366dab8c05c59b19db9a7166c676c002d9b6ae3c4d201daaac05c00719db2e26d8d9a9d389b6366a7000a01daaae69c00719db
noncomputable def c1883tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1342594836135) c1883trl c1883trr
noncomputable def c1883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1883tl c1883tr
noncomputable def c1883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xd8d871b59b100e31b340018000), (unpackWindows 9 3 5 0x4d3801709c4cb89cd2a015589a40028000), c1883t⟩
theorem c1883tll_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tll.values = true := by
  decide +kernel
theorem c1883tlr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tlr.values = true := by
  decide +kernel
theorem c1883tl_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2652887636184) c1883tll c1883tlr (by decide +kernel) c1883tll_closed c1883tlr_closed
theorem c1883trl_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883trl.values = true := by
  decide +kernel
theorem c1883trr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883trr.values = true := by
  decide +kernel
theorem c1883tr_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1342594836135) c1883trl c1883trr (by decide +kernel) c1883trl_closed c1883trr_closed
theorem c1883t_closed : every (GhostNGram.checkLocal c1883M c1883S 2) c1883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1883tl c1883tr (by decide +kernel) c1883tl_closed c1883tr_closed
noncomputable def c1883 : VerifiedNonhalting4 := ⟨c1883M,
  GhostNGram.check_neverHalts c1883M c1883S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1883t_closed)⟩
noncomputable def c1884M : Machine 4 := unpackMachine4 23758157217
noncomputable def c1884tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3333400f1303373ff0ccfc0f3f03ffc33cf0cc3c0f0f0cccc00030cc0c33c30cfcc0fcf0
noncomputable def c1884tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfccf330fcccc333300cccc330cccc300e00c080cc20000833cd33f343fcd030083c0e
noncomputable def c1884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c1884tl c1884tr
noncomputable def c1884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1884t⟩
theorem c1884tl_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884tl.values = true := by
  decide +kernel
theorem c1884tr_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884tr.values = true := by
  decide +kernel
theorem c1884t_closed : every (GhostNGram.checkLocal c1884M c1884S 2) c1884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c1884tl c1884tr (by decide +kernel) c1884tl_closed c1884tr_closed
noncomputable def c1884 : VerifiedNonhalting4 := ⟨c1884M,
  GhostNGram.check_neverHalts c1884M c1884S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1884t_closed)⟩
noncomputable def c1885M : Machine 4 := unpackMachine4 23759597217
noncomputable def c1885tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf340fcd00fc4c0cd00f3433f00ffc0f0f0000c330303f3c000f1
noncomputable def c1885tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f33cfc333303cccc03f0c3383cce033c83cf20c038c033
noncomputable def c1885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1885tl c1885tr
noncomputable def c1885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1885t⟩
theorem c1885tl_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tl.values = true := by
  decide +kernel
theorem c1885tr_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885tr.values = true := by
  decide +kernel
theorem c1885t_closed : every (GhostNGram.checkLocal c1885M c1885S 2) c1885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1885tl c1885tr (by decide +kernel) c1885tl_closed c1885tr_closed
noncomputable def c1885 : VerifiedNonhalting4 := ⟨c1885M,
  GhostNGram.check_neverHalts c1885M c1885S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1885t_closed)⟩
noncomputable def c1886M : Machine 4 := unpackMachine4 719453277
noncomputable def c1886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccc0e00cf0320ff73fdc0380fd03c70f1303003030c0cf033330fd
noncomputable def c1886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1886t⟩
theorem c1886t_closed : every (GhostNGram.checkLocal c1886M c1886S 1) c1886t.values = true := by
  decide +kernel
noncomputable def c1886 : VerifiedNonhalting4 := ⟨c1886M,
  GhostNGram.check_neverHalts c1886M c1886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1886t_closed)⟩
noncomputable def c1887M : Machine 4 := unpackMachine4 3276893537
noncomputable def c1887tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc3c3f00cfc333f000fc303f0000c03030cc0c0c3f0
noncomputable def c1887tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303ccffc0fff0fffc3cff003fc30ff033fc03ff0
noncomputable def c1887tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c1887tlll c1887tllr
noncomputable def c1887tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333fc00ff303fc0cff3c0fc003f300fc303f030fc
noncomputable def c1887tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fffc0fff33ffc3fff0cffcfcff00ffcc3ff3cffc
noncomputable def c1887tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62460) c1887tlrl c1887tlrr
noncomputable def c1887tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208956) c1887tll c1887tlr
noncomputable def c1887trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff10ffc73ff13ffc4cff1c03c40ff1c3fc7cff1
noncomputable def c1887trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cffd03ff70ffd33ff7c0fd003f700fd303f703fd
noncomputable def c1887trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c1887trll c1887trlr
noncomputable def c1887trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fceccf38f3cefcf38300ecfff4fffdffff433ce
noncomputable def c1887trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfcf30f3fc3cf33f3cc0cf3ff3bffce300cfc0cf
noncomputable def c1887trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c1887trrl c1887trrr
noncomputable def c1887tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1887trl c1887trr
noncomputable def c1887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1887tl c1887tr
noncomputable def c1887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1887t⟩
theorem c1887tlll_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887tlll.values = true := by
  decide +kernel
theorem c1887tllr_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887tllr.values = true := by
  decide +kernel
theorem c1887tll_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c1887tlll c1887tllr (by decide +kernel) c1887tlll_closed c1887tllr_closed
theorem c1887tlrl_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887tlrl.values = true := by
  decide +kernel
theorem c1887tlrr_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887tlrr.values = true := by
  decide +kernel
theorem c1887tlr_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62460) c1887tlrl c1887tlrr (by decide +kernel) c1887tlrl_closed c1887tlrr_closed
theorem c1887tl_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208956) c1887tll c1887tlr (by decide +kernel) c1887tll_closed c1887tlr_closed
theorem c1887trll_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887trll.values = true := by
  decide +kernel
theorem c1887trlr_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887trlr.values = true := by
  decide +kernel
theorem c1887trl_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c1887trll c1887trlr (by decide +kernel) c1887trll_closed c1887trlr_closed
theorem c1887trrl_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887trrl.values = true := by
  decide +kernel
theorem c1887trrr_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887trrr.values = true := by
  decide +kernel
theorem c1887trr_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c1887trrl c1887trrr (by decide +kernel) c1887trrl_closed c1887trrr_closed
theorem c1887tr_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1887trl c1887trr (by decide +kernel) c1887trl_closed c1887trr_closed
theorem c1887t_closed : every (GhostNGram.checkLocal c1887M c1887S 2) c1887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1887tl c1887tr (by decide +kernel) c1887tl_closed c1887tr_closed
noncomputable def c1887 : VerifiedNonhalting4 := ⟨c1887M,
  GhostNGram.check_neverHalts c1887M c1887S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1887t_closed)⟩
noncomputable def c1888M : Machine 4 := unpackMachine4 4556893537
noncomputable def c1888tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2334cd35005500099dc000099a67132a70133ab0731c04ceac000881334d4000a04ceaa0aab800048c732e0001231cc3800018000000000600aa38000180000134cc600aa70133ab0
noncomputable def c1888tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa0001438002813350e539899d72e55952675cb9665499d72e58e62675cb96398000ee740550003b9d5398000ee740002663281639800267700000003281000099d62540552675cb9
noncomputable def c1888tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1436129728988) c1888tll c1888tlr
noncomputable def c1888trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2ab334cd55b2accd33556cab204cd559cc74d336262ab204cd559ccc81335562a9d34cd89b2a70133626731c04cd899cc700006262a9c000189b2a700006262a9c04cd89b2a74d33626
noncomputable def c1888trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x14e6266974f639899a5d3d595266974f63980025d3c055266974f665499a5d3d595000974f66540025d3d8e6000038301540000e0d4e6000038301540025d3d4e6000974f
noncomputable def c1888tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1979121349974) c1888trl c1888trr
noncomputable def c1888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 752039182) c1888tl c1888tr
noncomputable def c1888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x4d33026699a40048000), (unpackWindows 13 3 5 0x3999cab25565cc7654e2a9cc7314e6332a565402a80028000), c1888t⟩
theorem c1888tll_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888tll.values = true := by
  decide +kernel
theorem c1888tlr_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888tlr.values = true := by
  decide +kernel
theorem c1888tl_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1436129728988) c1888tll c1888tlr (by decide +kernel) c1888tll_closed c1888tlr_closed
theorem c1888trl_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888trl.values = true := by
  decide +kernel
theorem c1888trr_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888trr.values = true := by
  decide +kernel
theorem c1888tr_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1979121349974) c1888trl c1888trr (by decide +kernel) c1888trl_closed c1888trr_closed
theorem c1888t_closed : every (GhostNGram.checkLocal c1888M c1888S 2) c1888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 752039182) c1888tl c1888tr (by decide +kernel) c1888tl_closed c1888tr_closed
noncomputable def c1888 : VerifiedNonhalting4 := ⟨c1888M,
  GhostNGram.check_neverHalts c1888M c1888S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1888t_closed)⟩
noncomputable def c1889M : Machine 4 := unpackMachine4 16076893537
noncomputable def c1889tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0f03ff0cffc3303c0cfc333f0000c330303c0c00ff0
noncomputable def c1889tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffc0cff333fc3cff003fc0c3f330fc3c3f0c3fc
noncomputable def c1889tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c1889tll c1889tlr
noncomputable def c1889trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccff4c0fd0c3f730fd003c40ff10fff33ffc3fff3303d
noncomputable def c1889trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff300ccc0ff30ffc33ce33ff73ffd0c0383fce
noncomputable def c1889tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1889trl c1889trr
noncomputable def c1889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53244) c1889tl c1889tr
noncomputable def c1889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1889t⟩
theorem c1889tll_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889tll.values = true := by
  decide +kernel
theorem c1889tlr_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889tlr.values = true := by
  decide +kernel
theorem c1889tl_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c1889tll c1889tlr (by decide +kernel) c1889tll_closed c1889tlr_closed
theorem c1889trl_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889trl.values = true := by
  decide +kernel
theorem c1889trr_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889trr.values = true := by
  decide +kernel
theorem c1889tr_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1889trl c1889trr (by decide +kernel) c1889trl_closed c1889trr_closed
theorem c1889t_closed : every (GhostNGram.checkLocal c1889M c1889S 2) c1889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53244) c1889tl c1889tr (by decide +kernel) c1889tl_closed c1889tr_closed
noncomputable def c1889 : VerifiedNonhalting4 := ⟨c1889M,
  GhostNGram.check_neverHalts c1889M c1889S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1889t_closed)⟩
noncomputable def c1890M : Machine 4 := unpackMachine4 17356893537
noncomputable def c1890tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ec7cd33ab0000099a6711ec78133ab0000b34ceaa0aa78133ab02a9f34ceac0aab800048c7b2e0001231ec3800018000000000600aa38000180000134cc6000028133aa8
noncomputable def c1890tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x63d899a6790000000328163d8002677005526699e453d899a6791ecccd334d401540026770008cd334d42ab204cd351ecc81334d42ab334cd3514f600099dc
noncomputable def c1890tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2282960084) c1890tll c1890tlr
noncomputable def c1890trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a9e0001899ec78000626000a0001438002813350e000b34cd4380552675cbd53d899d72f54f60003b9d000099d62540550003b9d63d8000ee758f62675cbd
noncomputable def c1890trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x53d899a5f3d8f626697cf53d80025f3d8f600097cf015499a5f3d4f6000038363d80000e0dec7cd336267b1e04cd898aa7cd3362601540000e0c05500097cf
noncomputable def c1890tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732158965286) c1890trl c1890trr
noncomputable def c1890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40252033) c1890tl c1890tr
noncomputable def c1890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x4d33026699a40048000), (unpackWindows 7 3 5 0xf63caa7b1ec53d802a80028000), c1890t⟩
theorem c1890tll_closed : every (GhostNGram.checkLocal c1890M c1890S 2) c1890tll.values = true := by
  decide +kernel
theorem c1890tlr_closed : every (GhostNGram.checkLocal c1890M c1890S 2) c1890tlr.values = true := by
  decide +kernel
theorem c1890tl_closed : every (GhostNGram.checkLocal c1890M c1890S 2) c1890tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2282960084) c1890tll c1890tlr (by decide +kernel) c1890tll_closed c1890tlr_closed
theorem c1890trl_closed : every (GhostNGram.checkLocal c1890M c1890S 2) c1890trl.values = true := by
  decide +kernel
theorem c1890trr_closed : every (GhostNGram.checkLocal c1890M c1890S 2) c1890trr.values = true := by
  decide +kernel
theorem c1890tr_closed : every (GhostNGram.checkLocal c1890M c1890S 2) c1890tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732158965286) c1890trl c1890trr (by decide +kernel) c1890trl_closed c1890trr_closed
theorem c1890t_closed : every (GhostNGram.checkLocal c1890M c1890S 2) c1890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40252033) c1890tl c1890tr (by decide +kernel) c1890tl_closed c1890tr_closed
noncomputable def c1890 : VerifiedNonhalting4 := ⟨c1890M,
  GhostNGram.check_neverHalts c1890M c1890S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1890t_closed)⟩
noncomputable def c1891M : Machine 4 := unpackMachine4 719461337
noncomputable def c1891tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x154323230185438e2c2c845438e2c2c0014b203230000231c06002a2c0071c140000000060018240000600842400006007c6c000241c
noncomputable def c1891tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x76ad4325ef882ee44658d4190632c50ec7d0632c50ec00452bc8c9c6b1401f90c40a3071640545708716405456f80126c6c82ede4658d4
noncomputable def c1891tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 507918404) c1891tlll c1891tllr
noncomputable def c1891tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x229c725792c7ce52bc471818e4fc847187ce4fc8471876d52bc8d1476d4fc88d140a31628650456f9628650476acb205f0818e52bc4718
noncomputable def c1891tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0xa300032a258454000160d000101922150001919221500000030a010000e030a01229d625792c6b15625792c2a2c0000a011854000160d
noncomputable def c1891tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7358472616236) c1891tlrl c1891tlrr
noncomputable def c1891tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8155223711480) c1891tll c1891tlr
noncomputable def c1891trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x82ed92f6aad1904fc8768d7d04fc8768d82ed02f6aad6b14716968119052bc768d0044b204e6500454324e65229c71696817d052bc768d
noncomputable def c1891trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x56fa42382e50a31e2382e556f9e2382e50a3242382e5229d62896c96b1562896c976d4b208abd76d54328abd76d49368abd6b1401262d9
noncomputable def c1891trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8997338835629) c1891trll c1891trlr
noncomputable def c1891trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 10 0x76ac38e7c964f2c38e4a5a8b2c38e4a5a76ac000847e0014000180e001631c180e82ed62556f182ec01f572116140000e028ac40003e4a
noncomputable def c1891trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 9 0x56fa44672b30a31e4672730a32446727356f9e4672b3570800012034f2e32c4aa28b2e32c4aa20a30000120356f8007363b
noncomputable def c1891trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8155659271318) c1891trrl c1891trrr
noncomputable def c1891tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 8997002630897) c1891trl c1891trr
noncomputable def c1891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5980742167077) c1891tl c1891tr
noncomputable def c1891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 2 7 0x3f2244679192bc24d94328cb162858947252c8001f8c70716004838e001c000), (unpackWindows 16 2 7 0x6b155c27d0464156fa0bb76d5dab229e11518540110a30a8b0014000), c1891t⟩
theorem c1891tlll_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tlll.values = true := by
  decide +kernel
theorem c1891tllr_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tllr.values = true := by
  decide +kernel
theorem c1891tll_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 507918404) c1891tlll c1891tllr (by decide +kernel) c1891tlll_closed c1891tllr_closed
theorem c1891tlrl_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tlrl.values = true := by
  decide +kernel
theorem c1891tlrr_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tlrr.values = true := by
  decide +kernel
theorem c1891tlr_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7358472616236) c1891tlrl c1891tlrr (by decide +kernel) c1891tlrl_closed c1891tlrr_closed
theorem c1891tl_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8155223711480) c1891tll c1891tlr (by decide +kernel) c1891tll_closed c1891tlr_closed
theorem c1891trll_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891trll.values = true := by
  decide +kernel
theorem c1891trlr_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891trlr.values = true := by
  decide +kernel
theorem c1891trl_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8997338835629) c1891trll c1891trlr (by decide +kernel) c1891trll_closed c1891trlr_closed
theorem c1891trrl_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891trrl.values = true := by
  decide +kernel
theorem c1891trrr_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891trrr.values = true := by
  decide +kernel
theorem c1891trr_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8155659271318) c1891trrl c1891trrr (by decide +kernel) c1891trrl_closed c1891trrr_closed
theorem c1891tr_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 8997002630897) c1891trl c1891trr (by decide +kernel) c1891trl_closed c1891trr_closed
theorem c1891t_closed : every (GhostNGram.checkLocal c1891M c1891S 1) c1891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5980742167077) c1891tl c1891tr (by decide +kernel) c1891tl_closed c1891tr_closed
noncomputable def c1891 : VerifiedNonhalting4 := ⟨c1891M,
  GhostNGram.check_neverHalts c1891M c1891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1891t_closed)⟩
noncomputable def c1892M : Machine 4 := unpackMachine4 719461357
noncomputable def c1892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f70f133c7cf1f333c3100c0c3033300f1
noncomputable def c1892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033f0c8c0ef0380fdccf4f3dfcf70fd
noncomputable def c1892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1892tl c1892tr
noncomputable def c1892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1892t⟩
theorem c1892tl_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892tl.values = true := by
  decide +kernel
theorem c1892tr_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892tr.values = true := by
  decide +kernel
theorem c1892t_closed : every (GhostNGram.checkLocal c1892M c1892S 1) c1892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1892tl c1892tr (by decide +kernel) c1892tl_closed c1892tr_closed
noncomputable def c1892 : VerifiedNonhalting4 := ⟨c1892M,
  GhostNGram.check_neverHalts c1892M c1892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1892t_closed)⟩
noncomputable def c1893M : Machine 4 := unpackMachine4 719461377
noncomputable def c1893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f40f1c3c4c3d3333ccc00c0c303033c31
noncomputable def c1893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cff0e00cf0330c3b30e003b00e3038f0e
noncomputable def c1893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1893tl c1893tr
noncomputable def c1893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1893t⟩
theorem c1893tl_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tl.values = true := by
  decide +kernel
theorem c1893tr_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893tr.values = true := by
  decide +kernel
theorem c1893t_closed : every (GhostNGram.checkLocal c1893M c1893S 1) c1893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1893tl c1893tr (by decide +kernel) c1893tl_closed c1893tr_closed
noncomputable def c1893 : VerifiedNonhalting4 := ⟨c1893M,
  GhostNGram.check_neverHalts c1893M c1893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1893t_closed)⟩
noncomputable def c1894M : Machine 4 := unpackMachine4 719461557
noncomputable def c1894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f70f130f7c3df3f3c3100c0c3033f00f1
noncomputable def c1894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033fff7c32303b3fd33f7cfd0ff4ffd
noncomputable def c1894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1894tl c1894tr
noncomputable def c1894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1894t⟩
theorem c1894tl_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tl.values = true := by
  decide +kernel
theorem c1894tr_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894tr.values = true := by
  decide +kernel
theorem c1894t_closed : every (GhostNGram.checkLocal c1894M c1894S 1) c1894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1894tl c1894tr (by decide +kernel) c1894tl_closed c1894tr_closed
noncomputable def c1894 : VerifiedNonhalting4 := ⟨c1894M,
  GhostNGram.check_neverHalts c1894M c1894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1894t_closed)⟩
noncomputable def c1895M : Machine 4 := unpackMachine4 4559781217
noncomputable def c1895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcb3f23fcb0f2f0c80f20fcb0fd30f40fd03c403030c3c31c3c4032
noncomputable def c1895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf3f0cf0f3f00fc0cc00f033ffcecf38fcef338c0e0338cce0f38033
noncomputable def c1895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1895tl c1895tr
noncomputable def c1895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1895t⟩
theorem c1895tl_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tl.values = true := by
  decide +kernel
theorem c1895tr_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895tr.values = true := by
  decide +kernel
theorem c1895t_closed : every (GhostNGram.checkLocal c1895M c1895S 1) c1895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1895tl c1895tr (by decide +kernel) c1895tl_closed c1895tr_closed
noncomputable def c1895 : VerifiedNonhalting4 := ⟨c1895M,
  GhostNGram.check_neverHalts c1895M c1895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1895t_closed)⟩
noncomputable def c1896M : Machine 4 := unpackMachine4 21199781217
noncomputable def c1896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f70f130f7c3df3c3c3100c0c3033c00f1
noncomputable def c1896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c0fcc0e333bcce3ff7ffdf3f43fdcff7c32
noncomputable def c1896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1896tl c1896tr
noncomputable def c1896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1896t⟩
theorem c1896tl_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tl.values = true := by
  decide +kernel
theorem c1896tr_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896tr.values = true := by
  decide +kernel
theorem c1896t_closed : every (GhostNGram.checkLocal c1896M c1896S 1) c1896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1896tl c1896tr (by decide +kernel) c1896tl_closed c1896tr_closed
noncomputable def c1896 : VerifiedNonhalting4 := ⟨c1896M,
  GhostNGram.check_neverHalts c1896M c1896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1896t_closed)⟩
noncomputable def c1897M : Machine 4 := unpackMachine4 9679941217
noncomputable def c1897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf7cf130f433d03c70f100c0c30f0c4cf1
noncomputable def c1897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff03b033333fc32fcf40fdc3f4c0e
noncomputable def c1897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1897tl c1897tr
noncomputable def c1897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1897t⟩
theorem c1897tl_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897tl.values = true := by
  decide +kernel
theorem c1897tr_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897tr.values = true := by
  decide +kernel
theorem c1897t_closed : every (GhostNGram.checkLocal c1897M c1897S 1) c1897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1897tl c1897tr (by decide +kernel) c1897tl_closed c1897tr_closed
noncomputable def c1897 : VerifiedNonhalting4 := ⟨c1897M,
  GhostNGram.check_neverHalts c1897M c1897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1897t_closed)⟩
noncomputable def c1898M : Machine 4 := unpackMachine4 12239941217
noncomputable def c1898tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2b2a0001634059edd0bc065560000a04000000328100127742f000599dd0bc000000000600ac480001800012e842ee0004edd0bc0
noncomputable def c1898tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2d57bdbb304155bb6ecc12d56edbb304155ef6ecc12d5603bb3041559f6ecc10000e85ea940004217aa5055603bb304b559f6ecc1
noncomputable def c1898tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23085464229) c1898tlll c1898tllr
noncomputable def c1898tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaaf2001f6e800aba105ddaaca0000e08002800060e016a774177400aedd05dd0557b743304002ba17acd002a774177405aedd05dd
noncomputable def c1898tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x158000120eabc9f6edc2aaf2edbb70aabcef6edc2aaf2edef6eaabcef7bdbaaaf2776f6eaabceddbdbaaaf27def6eaabc80eedc2
noncomputable def c1898tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936819137978) c1898tlrl c1898tlrr
noncomputable def c1898tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91701972161) c1898tll c1898tlr
noncomputable def c1898trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16a7dba0bc05a80ee82f2b2a03ba0bc00a9f6e82f6556001dc5c0003a107170000e84120c15580077172d56001dc5c00a80ee82f
noncomputable def c1898trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x158774215c002ba109b30000774215c0029dd0857002bbdba0bc05aef6e82f002aedba0bc05abb6e82f2b2aedba0bcacaef6e82f
noncomputable def c1898trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 741585905711) c1898trll c1898trlr
noncomputable def c1898trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2d57b76dd9cb559ddb7676556776dd9c155eddb7672d5603edd9d95580fb767000bb74215c0566dd0857055603edd9c1559ddb767
noncomputable def c1898trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1955ef7b7676556ededd9c155ef7b7672d57bdedd9c155bb7b76705567dedd9cb559f7b76765567dedd9cb55bb7b767
noncomputable def c1898trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1741053343591) c1898trrl c1898trrr
noncomputable def c1898tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 115148887) c1898trl c1898trr
noncomputable def c1898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 69264515) c1898tl c1898tr
noncomputable def c1898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1bdeddbd9f7bdbb6776c07dba10dba077437b73b6e3edc03b80038000), (unpackWindows 9 3 5 0x1595016a005405632ab2d560aac0028000), c1898t⟩
theorem c1898tlll_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tlll.values = true := by
  decide +kernel
theorem c1898tllr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tllr.values = true := by
  decide +kernel
theorem c1898tll_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23085464229) c1898tlll c1898tllr (by decide +kernel) c1898tlll_closed c1898tllr_closed
theorem c1898tlrl_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tlrl.values = true := by
  decide +kernel
theorem c1898tlrr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tlrr.values = true := by
  decide +kernel
theorem c1898tlr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936819137978) c1898tlrl c1898tlrr (by decide +kernel) c1898tlrl_closed c1898tlrr_closed
theorem c1898tl_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91701972161) c1898tll c1898tlr (by decide +kernel) c1898tll_closed c1898tlr_closed
theorem c1898trll_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898trll.values = true := by
  decide +kernel
theorem c1898trlr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898trlr.values = true := by
  decide +kernel
theorem c1898trl_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 741585905711) c1898trll c1898trlr (by decide +kernel) c1898trll_closed c1898trlr_closed
theorem c1898trrl_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898trrl.values = true := by
  decide +kernel
theorem c1898trrr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898trrr.values = true := by
  decide +kernel
theorem c1898trr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1741053343591) c1898trrl c1898trrr (by decide +kernel) c1898trrl_closed c1898trrr_closed
theorem c1898tr_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 115148887) c1898trl c1898trr (by decide +kernel) c1898trl_closed c1898trr_closed
theorem c1898t_closed : every (GhostNGram.checkLocal c1898M c1898S 2) c1898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 69264515) c1898tl c1898tr (by decide +kernel) c1898tl_closed c1898tr_closed
noncomputable def c1898 : VerifiedNonhalting4 := ⟨c1898M,
  GhostNGram.check_neverHalts c1898M c1898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1898t_closed)⟩
noncomputable def c1899M : Machine 4 := unpackMachine4 22479941217
noncomputable def c1899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7c3d03f70fd03c70f100c0c30f0c4c3d
noncomputable def c1899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff303b03333ffffd0ff73fd3ff7c32
noncomputable def c1899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1899tl c1899tr
noncomputable def c1899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1899t⟩
theorem c1899tl_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899tl.values = true := by
  decide +kernel
theorem c1899tr_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899tr.values = true := by
  decide +kernel
theorem c1899t_closed : every (GhostNGram.checkLocal c1899M c1899S 1) c1899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1899tl c1899tr (by decide +kernel) c1899tl_closed c1899tr_closed
noncomputable def c1899 : VerifiedNonhalting4 := ⟨c1899M,
  GhostNGram.check_neverHalts c1899M c1899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1899t_closed)⟩
noncomputable def c1900M : Machine 4 := unpackMachine4 4559477217
noncomputable def c1900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333f033303cc0ec0cb00e00cc3fd03f70fd03c403030c0cf0c3c73fd
noncomputable def c1900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1900t⟩
theorem c1900t_closed : every (GhostNGram.checkLocal c1900M c1900S 1) c1900t.values = true := by
  decide +kernel
noncomputable def c1900 : VerifiedNonhalting4 := ⟨c1900M,
  GhostNGram.check_neverHalts c1900M c1900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1900t_closed)⟩
noncomputable def c1901M : Machine 4 := unpackMachine4 4559797217
noncomputable def c1901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f033303f3ce30383ce00cccf2c3f7032c3c403030c00f103f400e
noncomputable def c1901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1901t⟩
theorem c1901t_closed : every (GhostNGram.checkLocal c1901M c1901S 1) c1901t.values = true := by
  decide +kernel
noncomputable def c1901 : VerifiedNonhalting4 := ⟨c1901M,
  GhostNGram.check_neverHalts c1901M c1901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1901t_closed)⟩
noncomputable def c1902M : Machine 4 := unpackMachine4 23758197217
noncomputable def c1902tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c030f0cc3c33330000c33030cf0c33f30
noncomputable def c1902tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff4c0fd333f73ff00cfc333f00ffc000f1
noncomputable def c1902tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c1902tlll c1902tllr
noncomputable def c1902tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303080f020fc080c0203ff4cffd000083302
noncomputable def c1902tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303380c0e0f038cfc200f08c3c203f08300e
noncomputable def c1902tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52418) c1902tlrl c1902tlrr
noncomputable def c1902tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1902tll c1902tlr
noncomputable def c1902trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ccccc3300ccccfce00f38c3ce03f38c033
noncomputable def c1902trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3cff033fcccff0c3f33ccf003fcc0ff3c3f
noncomputable def c1902trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c1902trll c1902trlr
noncomputable def c1902trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcffff0fff0ffff33ffc0ffc33ff03fff3cffc33fc3cffcc3fc00ffc03fc30ff033fc03ff
noncomputable def c1902tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212799) c1902trl c1902trr
noncomputable def c1902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c1902tl c1902tr
noncomputable def c1902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1902t⟩
theorem c1902tlll_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902tlll.values = true := by
  decide +kernel
theorem c1902tllr_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902tllr.values = true := by
  decide +kernel
theorem c1902tll_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c1902tlll c1902tllr (by decide +kernel) c1902tlll_closed c1902tllr_closed
theorem c1902tlrl_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902tlrl.values = true := by
  decide +kernel
theorem c1902tlrr_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902tlrr.values = true := by
  decide +kernel
theorem c1902tlr_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52418) c1902tlrl c1902tlrr (by decide +kernel) c1902tlrl_closed c1902tlrr_closed
theorem c1902tl_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1902tll c1902tlr (by decide +kernel) c1902tll_closed c1902tlr_closed
theorem c1902trll_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902trll.values = true := by
  decide +kernel
theorem c1902trlr_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902trlr.values = true := by
  decide +kernel
theorem c1902trl_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c1902trll c1902trlr (by decide +kernel) c1902trll_closed c1902trlr_closed
theorem c1902trr_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902trr.values = true := by
  decide +kernel
theorem c1902tr_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212799) c1902trl c1902trr (by decide +kernel) c1902trl_closed c1902trr_closed
theorem c1902t_closed : every (GhostNGram.checkLocal c1902M c1902S 2) c1902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c1902tl c1902tr (by decide +kernel) c1902tl_closed c1902tr_closed
noncomputable def c1902 : VerifiedNonhalting4 := ⟨c1902M,
  GhostNGram.check_neverHalts c1902M c1902S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1902t_closed)⟩
noncomputable def c1903M : Machine 4 := unpackMachine4 23759637217
noncomputable def c1903tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4ff1ffc40fdc3c43f100c0c3003c73f1
noncomputable def c1903tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcbcf20fcb3f203cb0f2cff4ffdfff4cf2
noncomputable def c1903tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1903tll c1903tlr
noncomputable def c1903trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf3ce3f3bfce333bcce30380cec3383ce
noncomputable def c1903trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccffc0fcc3f03ffcff
noncomputable def c1903tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c1903trl c1903trr
noncomputable def c1903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1903tl c1903tr
noncomputable def c1903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1903t⟩
theorem c1903tll_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903tll.values = true := by
  decide +kernel
theorem c1903tlr_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903tlr.values = true := by
  decide +kernel
theorem c1903tl_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1903tll c1903tlr (by decide +kernel) c1903tll_closed c1903tlr_closed
theorem c1903trl_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903trl.values = true := by
  decide +kernel
theorem c1903trr_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903trr.values = true := by
  decide +kernel
theorem c1903tr_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c1903trl c1903trr (by decide +kernel) c1903trl_closed c1903trr_closed
theorem c1903t_closed : every (GhostNGram.checkLocal c1903M c1903S 1) c1903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1903tl c1903tr (by decide +kernel) c1903tl_closed c1903tr_closed
noncomputable def c1903 : VerifiedNonhalting4 := ⟨c1903M,
  GhostNGram.check_neverHalts c1903M c1903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1903t_closed)⟩
noncomputable def c1904M : Machine 4 := unpackMachine4 25036917257
noncomputable def c1904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303bcfdcff70fdc0f40fd33f40f13f33fcc333003030c3c30f3330f1
noncomputable def c1904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3fff0ffff330ff3f330cc3f33fcc0ff
noncomputable def c1904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1904tl c1904tr
noncomputable def c1904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1904t⟩
theorem c1904tl_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904tl.values = true := by
  decide +kernel
theorem c1904tr_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904tr.values = true := by
  decide +kernel
theorem c1904t_closed : every (GhostNGram.checkLocal c1904M c1904S 1) c1904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1904tl c1904tr (by decide +kernel) c1904tl_closed c1904tr_closed
noncomputable def c1904 : VerifiedNonhalting4 := ⟨c1904M,
  GhostNGram.check_neverHalts c1904M c1904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1904t_closed)⟩
noncomputable def c1905M : Machine 4 := unpackMachine4 25036917277
noncomputable def c1905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ec3c40fdc3f7ccc00c0c3033300f1
noncomputable def c1905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffffccc3f03ff3f300cf0330fccff3
noncomputable def c1905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1905tl c1905tr
noncomputable def c1905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1905t⟩
theorem c1905tl_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tl.values = true := by
  decide +kernel
theorem c1905tr_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905tr.values = true := by
  decide +kernel
theorem c1905t_closed : every (GhostNGram.checkLocal c1905M c1905S 1) c1905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1905tl c1905tr (by decide +kernel) c1905tl_closed c1905tr_closed
noncomputable def c1905 : VerifiedNonhalting4 := ⟨c1905M,
  GhostNGram.check_neverHalts c1905M c1905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1905t_closed)⟩
noncomputable def c1906M : Machine 4 := unpackMachine4 25036917457
noncomputable def c1906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303bcfdfff70fdf0f40fd33f40f13ff3ffc33f003030c3c30f3f30f1
noncomputable def c1906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3fff0ffff330ff3f3f0cc3f33fcc0ff
noncomputable def c1906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1906tl c1906tr
noncomputable def c1906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1906t⟩
theorem c1906tl_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tl.values = true := by
  decide +kernel
theorem c1906tr_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906tr.values = true := by
  decide +kernel
theorem c1906t_closed : every (GhostNGram.checkLocal c1906M c1906S 1) c1906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1906tl c1906tr (by decide +kernel) c1906tl_closed c1906tr_closed
noncomputable def c1906 : VerifiedNonhalting4 := ⟨c1906M,
  GhostNGram.check_neverHalts c1906M c1906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1906t_closed)⟩
noncomputable def c1907M : Machine 4 := unpackMachine4 25036917477
noncomputable def c1907tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ec3c40fdc3f7cfc00c0c3033f00f1
noncomputable def c1907tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fcff3c0cc3f3cfcfff3
noncomputable def c1907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1907tl c1907tr
noncomputable def c1907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1907t⟩
theorem c1907tl_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907tl.values = true := by
  decide +kernel
theorem c1907tr_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907tr.values = true := by
  decide +kernel
theorem c1907t_closed : every (GhostNGram.checkLocal c1907M c1907S 1) c1907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1907tl c1907tr (by decide +kernel) c1907tl_closed c1907tr_closed
noncomputable def c1907 : VerifiedNonhalting4 := ⟨c1907M,
  GhostNGram.check_neverHalts c1907M c1907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1907t_closed)⟩
noncomputable def c1908M : Machine 4 := unpackMachine4 1996933277
noncomputable def c1908tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3cde2540550003c9d0000000ca04aaa007945c7aa801e51700005e2328144b601e6ea000066f1180000a01e6ea36a3800018000000000600aa380001804498000060154466f1bc8
noncomputable def c1908tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1543cde91e8f50f37a4796d40000e0d544000396601540000e0e889000060f000b9bc5438002800050e44b6000143a8890003db12aa978dde85eaa5e377a1a2243cde3b5547e6f155e
noncomputable def c1908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2591207472285) c1908tl c1908tr
noncomputable def c1908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x791e6f9bc40018000), (unpackWindows 11 3 5 0x896deaa1554a224aa3e5b551ea0154aa200028000), c1908t⟩
theorem c1908tl_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tl.values = true := by
  decide +kernel
theorem c1908tr_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908tr.values = true := by
  decide +kernel
theorem c1908t_closed : every (GhostNGram.checkLocal c1908M c1908S 2) c1908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2591207472285) c1908tl c1908tr (by decide +kernel) c1908tl_closed c1908tr_closed
noncomputable def c1908 : VerifiedNonhalting4 := ⟨c1908M,
  GhostNGram.check_neverHalts c1908M c1908S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1908t_closed)⟩
noncomputable def c1909M : Machine 4 := unpackMachine4 1996933457
noncomputable def c1909tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xca04aa900716b42aa401dd350aa900716a400000000600aa3800018000017abc6000028077aa8
noncomputable def c1909tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1543bd64fc002deaf50e01540000e0d52480038dd00003bd5e540550003b9d549a000e314002800050e
noncomputable def c1909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90059393) c1909tl c1909tr
noncomputable def c1909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x771deb7abc0018000), (unpackWindows 4 3 5 0x2aa402a80028000), c1909t⟩
theorem c1909tl_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909tl.values = true := by
  decide +kernel
theorem c1909tr_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909tr.values = true := by
  decide +kernel
theorem c1909t_closed : every (GhostNGram.checkLocal c1909M c1909S 2) c1909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90059393) c1909tl c1909tr (by decide +kernel) c1909tl_closed c1909tr_closed
noncomputable def c1909 : VerifiedNonhalting4 := ⟨c1909M,
  GhostNGram.check_neverHalts c1909M c1909S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1909t_closed)⟩
noncomputable def c1910M : Machine 4 := unpackMachine4 1996933477
noncomputable def c1910tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x6ca59d651259096ca4593df586db29164f7d60014a4593df5858951d64f7cc0a5897594595015b29164f7d6143130037592800001d6510c0000050037592884a1c00000c0000000000030014a1c00000c013287000003002543000000c00952100375928
noncomputable def c1910tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x96db64f7db295896d93df6ca456db64f7db290001593df6ca4529665164f256ca5994593c94015b64f7db29313280003747400000dd65115005280003747400000000c5016ca5800dd2590950c0000d3740000194431405484a0000dd1d
noncomputable def c1910tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 90804202195300) c1910tll c1910tlr
noncomputable def c1910trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x56dd64f29f896db4593ca7e6db6d164f29f9625b4593ca7e29624000351d8015b4593ca7e15b6d164f29f8000575944a0e50c4c00002838952100000a0e589503759461562540000e1312543037593d34a58964f7db510001400002838a5890dd65446
noncomputable def c1910trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1625400374c676db28375958fc014a0dd6564715b28375958fc96ca6516563f6db29945958fc96ca0dd6563f589500000303cc4ca000007035212800001c0db6db7593ca7e15b6dd64f29f896db7593ca7e0052800001c0c56ca6516563f
noncomputable def c1910tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 389619930876542) c1910trl c1910trr
noncomputable def c1910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 482528384768809) c1910tl c1910tr
noncomputable def c1910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x374375965165d6517593d164f0000c0000), (unpackWindows 20 3 6 0x25485b6db25b6c56db5896c015b6ca58529658951431325431484a6db2896ca15b28c4ca00528a589000140000), c1910t⟩
theorem c1910tll_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tll.values = true := by
  decide +kernel
theorem c1910tlr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tlr.values = true := by
  decide +kernel
theorem c1910tl_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 90804202195300) c1910tll c1910tlr (by decide +kernel) c1910tll_closed c1910tlr_closed
theorem c1910trl_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910trl.values = true := by
  decide +kernel
theorem c1910trr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910trr.values = true := by
  decide +kernel
theorem c1910tr_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 389619930876542) c1910trl c1910trr (by decide +kernel) c1910trl_closed c1910trr_closed
theorem c1910t_closed : every (GhostNGram.checkLocal c1910M c1910S 2) c1910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 482528384768809) c1910tl c1910tr (by decide +kernel) c1910tl_closed c1910tr_closed
noncomputable def c1910 : VerifiedNonhalting4 := ⟨c1910M,
  GhostNGram.check_neverHalts c1910M c1910S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1910t_closed)⟩
noncomputable def c1911M : Machine 4 := unpackMachine4 3277253217
noncomputable def c1911tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x314c0000a040560f2bdc82dd801c7722f760071dc8000a01e6ac0b76000bdc800000000600ac4800018000019abc602f76000bdc8
noncomputable def c1911tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f7b817bbb10158000f29405b817bbb12dee05eeec6ec9000058dbb240000a0400000032810001578ca040000f35795
noncomputable def c1911tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2496181305985) c1911tll c1911tlr
noncomputable def c1911trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2e6af60e298a0000c099228000302000a0001838ac900795d5016e38eeec4b7b8e3bbb1bdee38eeec6ec900038e5
noncomputable def c1911trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f760003947bdd800024bcb76007992f01583cd64fef7b807166ebdee002d9b805b8f2b66e2dee01c59b80560000483
noncomputable def c1911tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789066069614) c1911trl c1911trr
noncomputable def c1911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 777501617) c1911tl c1911tr
noncomputable def c1911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xf23cd4038e6af1e56002c0018000), (unpackWindows 13 3 5 0x5ef72dee02deec95eec2dd802b245318a6648a53140028000), c1911t⟩
theorem c1911tll_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911tll.values = true := by
  decide +kernel
theorem c1911tlr_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911tlr.values = true := by
  decide +kernel
theorem c1911tl_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2496181305985) c1911tll c1911tlr (by decide +kernel) c1911tll_closed c1911tlr_closed
theorem c1911trl_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911trl.values = true := by
  decide +kernel
theorem c1911trr_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911trr.values = true := by
  decide +kernel
theorem c1911tr_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789066069614) c1911trl c1911trr (by decide +kernel) c1911trl_closed c1911trr_closed
theorem c1911t_closed : every (GhostNGram.checkLocal c1911M c1911S 2) c1911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 777501617) c1911tl c1911tr (by decide +kernel) c1911tl_closed c1911tr_closed
noncomputable def c1911 : VerifiedNonhalting4 := ⟨c1911M,
  GhostNGram.check_neverHalts c1911M c1911S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1911t_closed)⟩
noncomputable def c1912M : Machine 4 := unpackMachine4 3277413217
noncomputable def c1912tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbb240000a040560f2bdc82dd801c7722f760071dc8000a01e6ac0b76000bdc800000000600ac4800018000019abc602f76000bdc8
noncomputable def c1912tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5b8e3bbb12dee05eeec6f7b817bbb1000b95eeec40560003ca50001578ca06ec9000058d00003cd5e5405b817bbb1
noncomputable def c1912tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1912tll c1912tlr
noncomputable def c1912trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2e6af60e298c0000c08c630000302000a00018399228000302bdee38eeec4ac900795d5bb24000e3964530000302
noncomputable def c1912trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f760003947bdd800024bcb76007992f01583cd64fef7b807166ebdee002d9b805b8f2b66e2dee01c59b80560000483
noncomputable def c1912tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789066069614) c1912trl c1912trr
noncomputable def c1912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789080947633) c1912tl c1912tr
noncomputable def c1912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xf23cd4038e6af1e56002c0018000), (unpackWindows 13 3 5 0x5ef72dee02deec95eec2dd802b0c6314c6914cc9140028000), c1912t⟩
theorem c1912tll_closed : every (GhostNGram.checkLocal c1912M c1912S 2) c1912tll.values = true := by
  decide +kernel
theorem c1912tlr_closed : every (GhostNGram.checkLocal c1912M c1912S 2) c1912tlr.values = true := by
  decide +kernel
theorem c1912tl_closed : every (GhostNGram.checkLocal c1912M c1912S 2) c1912tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1912tll c1912tlr (by decide +kernel) c1912tll_closed c1912tlr_closed
theorem c1912trl_closed : every (GhostNGram.checkLocal c1912M c1912S 2) c1912trl.values = true := by
  decide +kernel
theorem c1912trr_closed : every (GhostNGram.checkLocal c1912M c1912S 2) c1912trr.values = true := by
  decide +kernel
theorem c1912tr_closed : every (GhostNGram.checkLocal c1912M c1912S 2) c1912tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789066069614) c1912trl c1912trr (by decide +kernel) c1912trl_closed c1912trr_closed
theorem c1912t_closed : every (GhostNGram.checkLocal c1912M c1912S 2) c1912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789080947633) c1912tl c1912tr (by decide +kernel) c1912tl_closed c1912tr_closed
noncomputable def c1912 : VerifiedNonhalting4 := ⟨c1912M,
  GhostNGram.check_neverHalts c1912M c1912S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1912t_closed)⟩
noncomputable def c1913M : Machine 4 := unpackMachine4 3277573217
noncomputable def c1913tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xce59babfb20b960071ec8ce583dafb200560f6bec82e583dafb20b966eafec82e58002fb21922807ba98000a01eeec0ac4800018000000000600a6480001800001bbbc603396000bec8
noncomputable def c1913tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x173b5f72c4b9ced7dcb1ce7205f72c405c817dcb12e7205f72c4002ed7dcb1914c000f6972c90f7579500003ddde540005de3281cb240000a040000003281cb2400016340560003da5
noncomputable def c1913tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3544959098568) c1913tll c1913tlr
noncomputable def c1913trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2e72002d9db39c800b676000a000183b2c900038ed648a0000c08002eeef60ecb2401ed754b9c8e3dcb1ce7238f72c739cd5fdcb1017357f72c4b9cd5fdcb1017238f72c4ac9007b5dd
noncomputable def c1913trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1583dde4ff3960003947ce5801ee4bf396000092f2e5801ee4bf3960f7593f914c000120cb9c8071676ce7201c59d8b9ceeaf6762e723dad9db39c8f6b676ce73babd9d80560000483
noncomputable def c1913tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24846448246) c1913trl c1913trr
noncomputable def c1913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3546818272433) c1913tl c1913tr
noncomputable def c1913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3d8f771eea01c7777eeaf1ed6002c0018000), (unpackWindows 11 3 5 0x19ce4b9c80b9cb259cb0b9600ac914cc9140028000), c1913t⟩
theorem c1913tll_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tll.values = true := by
  decide +kernel
theorem c1913tlr_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tlr.values = true := by
  decide +kernel
theorem c1913tl_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3544959098568) c1913tll c1913tlr (by decide +kernel) c1913tll_closed c1913tlr_closed
theorem c1913trl_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913trl.values = true := by
  decide +kernel
theorem c1913trr_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913trr.values = true := by
  decide +kernel
theorem c1913tr_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24846448246) c1913trl c1913trr (by decide +kernel) c1913trl_closed c1913trr_closed
theorem c1913t_closed : every (GhostNGram.checkLocal c1913M c1913S 2) c1913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3546818272433) c1913tl c1913tr (by decide +kernel) c1913tl_closed c1913tr_closed
noncomputable def c1913 : VerifiedNonhalting4 := ⟨c1913M,
  GhostNGram.check_neverHalts c1913M c1913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1913t_closed)⟩
noncomputable def c1914M : Machine 4 := unpackMachine4 3278053217
noncomputable def c1914tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xce5801c7b232c900002812e58033fb2339600cfec82e5801c7b20b96000bec8ce58002fb200006eef18000000000600ac48000180000a01eeec00560f6bec8
noncomputable def c1914tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ed7dcb1017267f72c405c817dcb12e7205f72c739c817dcb100003ddde572c90000a990001778ca072c9000058dcb240019e540560003da5
noncomputable def c1914tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1914tll c1914tlr
noncomputable def c1914trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbbbbd838b9c800b676648a0000c0992a8000302000a000183b2c900067d52b2401ed774b9c8e3dcb1ce7267f72c405c8e3dcb1ce7238f72c72c900038ed
noncomputable def c1914trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x560f7793fce58000e51f396000092f2e5801ee4bf396000693f2e7201c59db39c807167601723dad9d8b9c80cf676ce72033d9d80560000483
noncomputable def c1914tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3546703509110) c1914trl c1914trr
noncomputable def c1914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 797951646897) c1914tl c1914tr
noncomputable def c1914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3d8f7700e3bbbc0678f6b001600180018000), (unpackWindows 9 3 5 0x67392e7202e72c9672c2e5802b00028000), c1914t⟩
theorem c1914tll_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914tll.values = true := by
  decide +kernel
theorem c1914tlr_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914tlr.values = true := by
  decide +kernel
theorem c1914tl_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1914tll c1914tlr (by decide +kernel) c1914tll_closed c1914tlr_closed
theorem c1914trl_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914trl.values = true := by
  decide +kernel
theorem c1914trr_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914trr.values = true := by
  decide +kernel
theorem c1914tr_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3546703509110) c1914trl c1914trr (by decide +kernel) c1914trl_closed c1914trr_closed
theorem c1914t_closed : every (GhostNGram.checkLocal c1914M c1914S 2) c1914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 797951646897) c1914tl c1914tr (by decide +kernel) c1914tl_closed c1914tr_closed
noncomputable def c1914 : VerifiedNonhalting4 := ⟨c1914M,
  GhostNGram.check_neverHalts c1914M c1914S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1914t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
