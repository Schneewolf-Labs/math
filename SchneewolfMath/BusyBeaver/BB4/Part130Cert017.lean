import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part130
noncomputable def c1968M : Machine 4 := unpackMachine4 3427899217
noncomputable def c1968tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 10 0x19151700000368b4000001a70f6981900000000369c606400064400000da2d00019f00369c3d820454300000004010000000000000c0001912c0000003004545cb0000000c0000000000000c401
noncomputable def c1968tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x1c3da6060281118900000018091520440000006020000000000c41808000018369c3da7d00019100369c6144019150000369c5d19150c0000da49c4624624000000602
noncomputable def c1968tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1649271020613) c1968tll c1968tlr
noncomputable def c1968trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x91891800000090345481100000351a8000644369c3d46a0001910000da51c801915000da4a0320001910000002c3864545c000000b0e52045400000480c8000018369c61f46
noncomputable def c1968trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x1915000000d76b1915200000da452c000019a70f6916300000600369c458c00001800000d113520446000000240d481150000000c0f811520000000444c01915000da70c3f
noncomputable def c1968tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1231894477027674371) c1968trl c1968trr
noncomputable def c1968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 14659487234) c1968tl c1968tr
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 4 6 0x369c69c3da0000da0da70f000003000000), (unpackWindows 14 4 6 0x811520191520191517520454006454454811000191811189189189520446446246246246000006000000), c1968t⟩
theorem c1968tll_closed : every (GhostNGram.checkLocal c1968M c1968S 3) c1968tll.values = true := by
  decide +kernel
theorem c1968tlr_closed : every (GhostNGram.checkLocal c1968M c1968S 3) c1968tlr.values = true := by
  decide +kernel
theorem c1968tl_closed : every (GhostNGram.checkLocal c1968M c1968S 3) c1968tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1649271020613) c1968tll c1968tlr (by decide +kernel) c1968tll_closed c1968tlr_closed
theorem c1968trl_closed : every (GhostNGram.checkLocal c1968M c1968S 3) c1968trl.values = true := by
  decide +kernel
theorem c1968trr_closed : every (GhostNGram.checkLocal c1968M c1968S 3) c1968trr.values = true := by
  decide +kernel
theorem c1968tr_closed : every (GhostNGram.checkLocal c1968M c1968S 3) c1968tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1231894477027674371) c1968trl c1968trr (by decide +kernel) c1968trl_closed c1968trr_closed
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 3) c1968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 14659487234) c1968tl c1968tr (by decide +kernel) c1968tl_closed c1968tr_closed
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 4707899217
noncomputable def c1969tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x156ee9b86d07dbb86e1b421eee1b86d001bba6e1b4006ee1b86d000000000600cf4800018084d2000060156ee1b86d0
noncomputable def c1969tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1a6e28640000003201000186e2865f6e8f1a6d087bba6e1b4006e8f1a6d055ba3c69b421ee8f1a6d0
noncomputable def c1969tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2160076752592) c1969tllll c1969tlllr
noncomputable def c1969tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f678f1aa417c143c6a9040678f1aa41559e3c6a9040030078d3d019e000f0955098003c257c26000f0955050f1aa41
noncomputable def c1969tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x559f86e2965f0561b8a59019f86e2967cf80078d4d82a001e3534cf80078d4db3e001e353550561b8a59
noncomputable def c1969tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2329901378113) c1969tllrl c1969tllrr
noncomputable def c1969tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15837721) c1969tlll c1969tllr
noncomputable def c1969tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20ab370dc757d9fa6e29661e7e9b8a59000cdc371d4067e9b8a59879f86e296550569b8a597c15a6e2965567e9b8a59
noncomputable def c1969tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb3ed8d371d60ab634dc7533ed8d371d5f0f370dc75b3ecdc371d7cfb370dc75543cdc371d4003634dc75
noncomputable def c1969tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 892068748405) c1969tlrll c1969tlrlr
noncomputable def c1969tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2cf869b8a79f3e186e29e60a869b8a7933e1a6e29e4cf861b8a79543d8d371d5f0f634dc7582a186e29e6cf861b8a79
noncomputable def c1969tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x33e0dc53ca9f09800048e82a0dc53ca8067800048e00000190c08000371430200018d50c09509800048e
noncomputable def c1969tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4189851454073) c1969tlrrl c1969tlrrr
noncomputable def c1969tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4190650031221) c1969tlrl c1969tlrr
noncomputable def c1969tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2158189316697) c1969tll c1969tlr
noncomputable def c1969trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2cfb3714ebe000cdc53afa0ab3714ebe33ecdc53afacf86354f2af3e0dc53caa0a86354f2a33e18d53cabcf86354f2a
noncomputable def c1969trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x543d8d53afacfb6354ebef3ed8d53afa0ab6354ebe543cdc53af9f0f3714ebe000d8d53af8cfb6354ebe
noncomputable def c1969trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4190603660990) c1969trlll c1969trllr
noncomputable def c1969trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x67b70d862879edc52d09505370d8627c14dc36189567b714b425414dc52d09f053714b42019edc52d09f67b714b42
noncomputable def c1969trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x879f8d36189567e34d8627d9f8d36189f05634d8627d9edc3618a1e7b70d86254158d36188067e34d862
noncomputable def c1969trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1470949808226) c1969trlrl c1969trlrr
noncomputable def c1969trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2134434467518) c1969trll c1969trlr
noncomputable def c1969trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20a869b853733e186e14decf861b8537f3e186e14dc00300037937c1401e21a8067807886a879e01e21aa0a861b8537
noncomputable def c1969trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x82ad86e1f4fcf80f1a537000d86e1f4ccf80f1a537b3e1a6e14dfcf869b853782a03c694decf80f1a537
noncomputable def c1969trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 891316569399) c1969trrll c1969trrlr
noncomputable def c1969trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb3eda6e1f4e0ab69b87d333eda6e1f4df0f61b87d3b3ed86e1f4fcfb61b87d3543d86e1f4c00369b87d3
noncomputable def c1969trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf3e0000e78e0a800039e333e0000e78d50f0f1a7d3543da6e1f4df0f69b87d3000c3c69f4df0f0f1a7d3
noncomputable def c1969trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4190656759763) c1969trrrl c1969trrrr
noncomputable def c1969trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 892113487827) c1969trrl c1969trrr
noncomputable def c1969tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444451682410) c1969trl c1969trr
noncomputable def c1969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3090286726954) c1969tl c1969tr
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1e35a6e30dc0078c69adc340018000), (unpackWindows 20 3 5 0x7c3ca87bcfb59f633ed0559f09aa13f3e167c0cf84150879efb3d56780cf7c14a8280030000), c1969t⟩
theorem c1969tllll_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tllll.values = true := by
  decide +kernel
theorem c1969tlllr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tlllr.values = true := by
  decide +kernel
theorem c1969tlll_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2160076752592) c1969tllll c1969tlllr (by decide +kernel) c1969tllll_closed c1969tlllr_closed
theorem c1969tllrl_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tllrl.values = true := by
  decide +kernel
theorem c1969tllrr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tllrr.values = true := by
  decide +kernel
theorem c1969tllr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2329901378113) c1969tllrl c1969tllrr (by decide +kernel) c1969tllrl_closed c1969tllrr_closed
theorem c1969tll_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15837721) c1969tlll c1969tllr (by decide +kernel) c1969tlll_closed c1969tllr_closed
theorem c1969tlrll_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tlrll.values = true := by
  decide +kernel
theorem c1969tlrlr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tlrlr.values = true := by
  decide +kernel
theorem c1969tlrl_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 892068748405) c1969tlrll c1969tlrlr (by decide +kernel) c1969tlrll_closed c1969tlrlr_closed
theorem c1969tlrrl_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tlrrl.values = true := by
  decide +kernel
theorem c1969tlrrr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tlrrr.values = true := by
  decide +kernel
theorem c1969tlrr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4189851454073) c1969tlrrl c1969tlrrr (by decide +kernel) c1969tlrrl_closed c1969tlrrr_closed
theorem c1969tlr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4190650031221) c1969tlrl c1969tlrr (by decide +kernel) c1969tlrl_closed c1969tlrr_closed
theorem c1969tl_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2158189316697) c1969tll c1969tlr (by decide +kernel) c1969tll_closed c1969tlr_closed
theorem c1969trlll_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969trlll.values = true := by
  decide +kernel
theorem c1969trllr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969trllr.values = true := by
  decide +kernel
theorem c1969trll_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4190603660990) c1969trlll c1969trllr (by decide +kernel) c1969trlll_closed c1969trllr_closed
theorem c1969trlrl_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969trlrl.values = true := by
  decide +kernel
theorem c1969trlrr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969trlrr.values = true := by
  decide +kernel
theorem c1969trlr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1470949808226) c1969trlrl c1969trlrr (by decide +kernel) c1969trlrl_closed c1969trlrr_closed
theorem c1969trl_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2134434467518) c1969trll c1969trlr (by decide +kernel) c1969trll_closed c1969trlr_closed
theorem c1969trrll_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969trrll.values = true := by
  decide +kernel
theorem c1969trrlr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969trrlr.values = true := by
  decide +kernel
theorem c1969trrl_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 891316569399) c1969trrll c1969trrlr (by decide +kernel) c1969trrll_closed c1969trrlr_closed
theorem c1969trrrl_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969trrrl.values = true := by
  decide +kernel
theorem c1969trrrr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969trrrr.values = true := by
  decide +kernel
theorem c1969trrr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4190656759763) c1969trrrl c1969trrrr (by decide +kernel) c1969trrrl_closed c1969trrrr_closed
theorem c1969trr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 892113487827) c1969trrl c1969trrr (by decide +kernel) c1969trrl_closed c1969trrr_closed
theorem c1969tr_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444451682410) c1969trl c1969trr (by decide +kernel) c1969trl_closed c1969trr_closed
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 2) c1969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3090286726954) c1969tl c1969tr (by decide +kernel) c1969tl_closed c1969tr_closed
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 5987899217
noncomputable def c1970tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1a2000f0b400069f8b1900003c6ac6406e8f1a7d800000000600d158000180955600006000000003201
noncomputable def c1970tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfc58c0a4c4800030200000190c08003634fc75000c01e35140688f1ab49346401e35552648000302
noncomputable def c1970tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2416590208045) c1970tll c1970tlr
noncomputable def c1970tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x8c9801e2bac0030f1a8db3464000eb8cd190f1a63f6564000183c0030003893000da7e236d893000048301a201e25a8c930000483932a000e588068800058e8caa00016380036356ec601a38d3e58ab260000483
noncomputable def c1970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 104162050) c1970tl c1970tr
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x78d69f800f18d3c0018000), (unpackWindows 13 3 5 0x4655932acac8d1900d1ac9919324c4a4c9624c64980030000), c1970t⟩
theorem c1970tll_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970tll.values = true := by
  decide +kernel
theorem c1970tlr_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970tlr.values = true := by
  decide +kernel
theorem c1970tl_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2416590208045) c1970tll c1970tlr (by decide +kernel) c1970tll_closed c1970tlr_closed
theorem c1970tr_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970tr.values = true := by
  decide +kernel
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 2) c1970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 104162050) c1970tl c1970tr (by decide +kernel) c1970tl_closed c1970tr_closed
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 8547899217
noncomputable def c1971tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x69b8b19019f8d2ab0006e8f1a6d80000000c804067a94aac000000000600cf4800018084d20000600067e94aac0
noncomputable def c1971tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3634dc75000c01e34f40678f1ab4133e001e35340032955d3d00003c6ac640678003c257c26000f0940036955d3d
noncomputable def c1971tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 44804889) c1971tll c1971tlr
noncomputable def c1971trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x67e95586a000d8d5baf8067e34d862019ea5561a8067800048e0000dc58c08000575630200018d58c09f09800048e
noncomputable def c1971trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xcf800039e3000da6e1f6c0032aba7db000c3c69f6ccf8694a557000c000de4ccf80f1a53733e0a52955ccf8634a557
noncomputable def c1971tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27783563370) c1971trl c1971trr
noncomputable def c1971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410370) c1971tl c1971tr
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x1e34aaeb4dc0078d2aaa5571a6e34ad294a5280018000), (unpackWindows 5 3 5 0x3e1333e0033c0030000), c1971t⟩
theorem c1971tll_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tll.values = true := by
  decide +kernel
theorem c1971tlr_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tlr.values = true := by
  decide +kernel
theorem c1971tl_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 44804889) c1971tll c1971tlr (by decide +kernel) c1971tll_closed c1971tlr_closed
theorem c1971trl_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971trl.values = true := by
  decide +kernel
theorem c1971trr_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971trr.values = true := by
  decide +kernel
theorem c1971tr_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27783563370) c1971trl c1971trr (by decide +kernel) c1971trl_closed c1971trr_closed
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 2) c1971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410370) c1971tl c1971tr (by decide +kernel) c1971tl_closed c1971tr_closed
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 9827899217
noncomputable def c1972tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x186da86406d8ed86d00000000c80400029b6a1901b6a529b4006de14a6d000000000600cf4800018084d2000060006ddb0a6d0
noncomputable def c1972tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd8536db40678ed8a4133e001db134003294db6d019ea52a904067e14aa41019e000ec95f098003b25000c01db0f4067db0aa41
noncomputable def c1972tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15567385) c1972tll c1972tlr
noncomputable def c1972trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x19f85361680036154dbe000d6c536f8067a94d85a019e0001239f09800048e00000190c0800036d430200016c50c080032954dbe
noncomputable def c1972trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x33e0000e76c00329b67d3000d86d9f4c0030ed87d333e185294dccf85b0a537019e01da188003000379333e0a5294dccf80ed8537
noncomputable def c1972tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27878545498) c1972trl c1972trr
noncomputable def c1972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 900782957) c1972tl c1972tr
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x1db186d94db0076b61b85354a6db0ac294a5280018000), (unpackWindows 5 3 5 0x3e1333e0033c0030000), c1972t⟩
theorem c1972tll_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tll.values = true := by
  decide +kernel
theorem c1972tlr_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tlr.values = true := by
  decide +kernel
theorem c1972tl_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15567385) c1972tll c1972tlr (by decide +kernel) c1972tll_closed c1972tlr_closed
theorem c1972trl_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972trl.values = true := by
  decide +kernel
theorem c1972trr_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972trr.values = true := by
  decide +kernel
theorem c1972tr_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27878545498) c1972trl c1972trr (by decide +kernel) c1972trl_closed c1972trr_closed
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 900782957) c1972tl c1972tr (by decide +kernel) c1972tl_closed c1972tr_closed
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 11107899217
noncomputable def c1973tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1ba3c69b4006ee9b86d07dbba6e1b43f6ee9b86d001bb86e1b41f6ee1b86d000000000600cf4800018084d20000603f6ee1b86d0
noncomputable def c1973tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30078d3d019e000f095f098003c25fc26000f09400069b8a19fdba3c69b400000003201000186e28640000f1aa19
noncomputable def c1973tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2159981733584) c1973tlll c1973tllr
noncomputable def c1973tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xfdbfa6e2967f6fe1b8a59019fa6e2965f6fe9b8a59b7e001e3534067e1b8a597dbe3c6a907f6f8f1aa4133e001e3535f6fe1b8a59
noncomputable def c1973tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x67800048e00000190c08000371430200018d50c08cfb634dc7533ecdc371d6dfb370dc75000d8d371d6dfb634dc75
noncomputable def c1973tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 863034485) c1973tlrl c1973tlrr
noncomputable def c1973tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27798907457) c1973tll c1973tlr
noncomputable def c1973trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x19edc36188067e34ab427dbf8d2ad0bf6fe34ab42019edc2ad09f6fb70ab42fc2600012380033714ebe000d8d53afbf6fb70ab42
noncomputable def c1973trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2dfb3714efe7dbe01e21abf6f807886a33ecdc53bfbf6fe34d862fdbedc36188067e34d8627dbf8d36188067807886a
noncomputable def c1973trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2160292059234) c1973trll c1973trlr
noncomputable def c1973trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xcf861b8537b7eda6e3eaccfb0f1afabb7ec3c6beaedfb61b8fabb7ed8d53bf8003000379333ed86e3eaccfb69b8fab
noncomputable def c1973trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2df800039e3000da6e1f4c0030f1a7d333e0000e78edf80f1a53733e1a6e14dedf869b853733e03c694dc00361b87d3
noncomputable def c1973trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3159050913079) c1973trrl c1973trrr
noncomputable def c1973tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 892115177214) c1973trl c1973trr
noncomputable def c1973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2132853916814) c1973tl c1973tr
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1e35a6e30dc0078c69adc340018000), (unpackWindows 11 3 5 0x1fb7df6fdbf633edf84df09dbf033e0033c0030000), c1973t⟩
theorem c1973tlll_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tlll.values = true := by
  decide +kernel
theorem c1973tllr_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tllr.values = true := by
  decide +kernel
theorem c1973tll_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2159981733584) c1973tlll c1973tllr (by decide +kernel) c1973tlll_closed c1973tllr_closed
theorem c1973tlrl_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tlrl.values = true := by
  decide +kernel
theorem c1973tlrr_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tlrr.values = true := by
  decide +kernel
theorem c1973tlr_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 863034485) c1973tlrl c1973tlrr (by decide +kernel) c1973tlrl_closed c1973tlrr_closed
theorem c1973tl_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27798907457) c1973tll c1973tlr (by decide +kernel) c1973tll_closed c1973tlr_closed
theorem c1973trll_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973trll.values = true := by
  decide +kernel
theorem c1973trlr_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973trlr.values = true := by
  decide +kernel
theorem c1973trl_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2160292059234) c1973trll c1973trlr (by decide +kernel) c1973trll_closed c1973trlr_closed
theorem c1973trrl_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973trrl.values = true := by
  decide +kernel
theorem c1973trrr_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973trrr.values = true := by
  decide +kernel
theorem c1973trr_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3159050913079) c1973trrl c1973trrr (by decide +kernel) c1973trrl_closed c1973trrr_closed
theorem c1973tr_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 892115177214) c1973trl c1973trr (by decide +kernel) c1973trl_closed c1973trr_closed
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 2) c1973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2132853916814) c1973tl c1973tr (by decide +kernel) c1973tl_closed c1973tr_closed
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 12387899217
noncomputable def c1974tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x114950000da2d00001c3da586400000da7161900644000368b4019f0da70f580000000000c00644b000003004952c00000c0000000000c401
noncomputable def c1974tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x19100000b0e0000000c4180800003da5860200001a716180891890000060200644369c5924645200369c5500019a70f69f5980900000602
noncomputable def c1974tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 25773382725) c1974tll c1974tlr
noncomputable def c1974trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x15660000009030064400da49c8624600000903809180000240d98150000d26a81564000080c864590da7203200019a7167d18019169c3d26a
noncomputable def c1974trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x4598000da55cc00060da7115b19148000355ac019169c3194b000180003444c64520da70c3f66054000c652c000670f6915b
noncomputable def c1974tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 568799698881551) c1974trl c1974trr
noncomputable def c1974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 304105159396110) c1974tl c1974tr
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0xda71c3da00369a70f0000c0000), (unpackWindows 14 3 6 0x559811660815646459660551495191480191660249189809186246000180000), c1974t⟩
theorem c1974tll_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974tll.values = true := by
  decide +kernel
theorem c1974tlr_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974tlr.values = true := by
  decide +kernel
theorem c1974tl_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 25773382725) c1974tll c1974tlr (by decide +kernel) c1974tll_closed c1974tlr_closed
theorem c1974trl_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974trl.values = true := by
  decide +kernel
theorem c1974trr_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974trr.values = true := by
  decide +kernel
theorem c1974tr_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 568799698881551) c1974trl c1974trr (by decide +kernel) c1974trl_closed c1974trr_closed
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 2) c1974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 304105159396110) c1974tl c1974tr (by decide +kernel) c1974tl_closed c1974tr_closed
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 14947899217
noncomputable def c1975tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f258f118f80000000c805f2580788e87c9718c63e1f25e2318f801ba3c69b6006ec63e6d800000000600cf480001809552000060006ee23e6d8
noncomputable def c1975tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x19f18fad24cf90f11f2d000c01e34f40678f1ab497caa000f094cf94631f2d0001e6e2c640000f1ab19019e000f094cf96231f2d
noncomputable def c1975tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 110856985) c1975tll c1975tlr
noncomputable def c1975trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xd1f5baf8067800048e7caa00012380036356ebe00000190c08000371630233e401e3554003634dc75000d1f371d40006356302
noncomputable def c1975trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x33e4000eb8c00369b87db000de6e1f6c0030f1a7db33e43c696dccf9463e5b7019f1f36588067807896a000c000de4ccf9623e5b7
noncomputable def c1975tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27887196514) c1975trl c1975trr
noncomputable def c1975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27886086985) c1975tl c1975tr
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x623e8c7c3c6bcdc69b800f03c47118c6318f9b8d340018000), (unpackWindows 5 3 5 0x3e5533e4033c0030000), c1975t⟩
theorem c1975tll_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975tll.values = true := by
  decide +kernel
theorem c1975tlr_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975tlr.values = true := by
  decide +kernel
theorem c1975tl_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 110856985) c1975tll c1975tlr (by decide +kernel) c1975tll_closed c1975tlr_closed
theorem c1975trl_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975trl.values = true := by
  decide +kernel
theorem c1975trr_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975trr.values = true := by
  decide +kernel
theorem c1975tr_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27887196514) c1975trl c1975trr (by decide +kernel) c1975trl_closed c1975trr_closed
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 2) c1975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27886086985) c1975tl c1975tr (by decide +kernel) c1975tl_closed c1975tr_closed
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part130
