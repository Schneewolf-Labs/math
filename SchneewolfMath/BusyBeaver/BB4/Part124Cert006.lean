import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part124
noncomputable def c600M : Machine 4 := unpackMachine4 18684945597
noncomputable def c600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe3ff8cfdf3f403e33f0ffc00c3c3030f00c1
noncomputable def c600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3ff0cc0f30fcc0ff
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c600t⟩
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tl.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tr.values = true := by
  decide +kernel
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 830097217
noncomputable def c601t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3300083002000f8300d000c0c001003070002
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c601t⟩
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 2) c601t.values = true := by
  decide +kernel
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 831697217
noncomputable def c602tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4d2403b651409a00ed94594a403b651692900079354d24001e4d692900ed945001e00028b6529000091da4a400024740fa00002010000000060252900002010000000c8065290007935
noncomputable def c602tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x12d8c6974004c631a5d026918c651692946319454d2518c65140049db1a5d0268d8c651692936319454d24d8c651409a1db1945a4a476c65153491db194594a4d8c65165294631945
noncomputable def c602tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2553657628997) c602tll c602tlr
noncomputable def c602trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4d2476c632809a1db18ca94a476c632a92900ed8ca4d2403b632a9291db18ca000076c6ef80fa0007692000118c6e9a52900076927d080000e08002000058ea4a4001da4a52900ed8ca
noncomputable def c602trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x46374830000002de4c004c6318d2001e03b6348004b6318d20000d8dd20e92946318ca4d2518c632809a36318caa4a4d8c632934936318ca94a518c632809a46318ca
noncomputable def c602tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2553683318986) c602trl c602trr
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2551747445634) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2318b6313b6203b40038000), (unpackWindows 8 3 5 0x3e804d1349525294a4003c0048000), c602t⟩
theorem c602tll_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tll.values = true := by
  decide +kernel
theorem c602tlr_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tlr.values = true := by
  decide +kernel
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2553657628997) c602tll c602tlr (by decide +kernel) c602tll_closed c602tlr_closed
theorem c602trl_closed : every (GhostNGram.checkLocal c602M c602S 2) c602trl.values = true := by
  decide +kernel
theorem c602trr_closed : every (GhostNGram.checkLocal c602M c602S 2) c602trr.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2553683318986) c602trl c602trr (by decide +kernel) c602trl_closed c602trr_closed
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 2) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2551747445634) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 830105217
noncomputable def c603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf3300803e30340300307002
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c603t⟩
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  decide +kernel
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 11069793217
noncomputable def c604t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3000f003cc000f000f8000230008c0330033400c10c0373030000c03030cc004c0cd
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c604t⟩
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 2) c604t.values = true := by
  decide +kernel
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 23869793217
noncomputable def c605tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333400cd30334330d0c037300dccc3400c1cccc3300100cc000300c0c330300ccc00cc1
noncomputable def c605tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc0cff003f00cfcccf3303cc0cf3000fcc033000f8033e03308c00200308c0c23330800f3
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c605t⟩
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tl.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 2) c605tr.values = true := by
  decide +kernel
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 2) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 830113217
noncomputable def c606tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33002fc034c0020c008300d000c3300100304f00d
noncomputable def c606tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f30c3cf30f33c3cfc033300fbc03e300cc00f3
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c606t⟩
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tl.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 2) c606tr.values = true := by
  decide +kernel
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 2) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 21310593217
noncomputable def c607tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff030043f0cfc0ff0c3c0cf000c0c3003c3cf0
noncomputable def c607tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccd3f07fc1c3043c1cf04c0d
noncomputable def c607tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c607tll c607tlr
noncomputable def c607trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303303cf0fe0ffb3fec0c803ecf34fcdff340fe
noncomputable def c607trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffffcc03f0fcf3f33fcf03f
noncomputable def c607tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c607trl c607trr
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c607t⟩
theorem c607tll_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tll.values = true := by
  decide +kernel
theorem c607tlr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tlr.values = true := by
  decide +kernel
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c607tll c607tlr (by decide +kernel) c607tll_closed c607tlr_closed
theorem c607trl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607trl.values = true := by
  decide +kernel
theorem c607trr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607trr.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c607trl c607trr (by decide +kernel) c607trl_closed c607trr_closed
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 17471393217
noncomputable def c608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff0f303ff03300f8c3e03cf3cd30343cd030403033c0c01c307032
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c608t⟩
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  decide +kernel
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 8511713217
noncomputable def c609tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc303c0c3f030030c03030000c0c030f00c33030
noncomputable def c609tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30cccc0f330fccc3fc300f0c33c303f0c03330
noncomputable def c609tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248880) c609tllll c609tlllr
noncomputable def c609tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c1cfc0400c10c3073c013fcc3ff30cc0073301
noncomputable def c609tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc037300d3c0373fc1fc3073cc1ccf04300d
noncomputable def c609tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c609tllrl c609tllrr
noncomputable def c609tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212784) c609tlll c609tllr
noncomputable def c609tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cdcfc34ff0d00337330dcf034fc0dff034f30d
noncomputable def c609tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ccd33337cccd0f337f0cd0c33730cd3c3340ccd
noncomputable def c609tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245965) c609tlrll c609tlrlr
noncomputable def c609tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcd0ff373fcd3ff34f3cdff33433cdccf37f3cd
noncomputable def c609tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3cb30f2333c8c0f2330c8c33233cc830f2
noncomputable def c609tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c609tlrrl c609tlrrr
noncomputable def c609tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c609tlrl c609tlrr
noncomputable def c609tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c609tll c609tlr
noncomputable def c609trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03ecffc8003e300f8cff230fc833f2ccfc83ff2
noncomputable def c609trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3fe333f803fe30ff8cf3e330fbcc3e30cf8c0fe
noncomputable def c609trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3134) c609trlll c609trllr
noncomputable def c609trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf33f30ccc333f0ccfc03333ffbcffe300cccc33
noncomputable def c609trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333ccf0f3fc3cc30f3003ccc0f3f03cf30f3
noncomputable def c609trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249651) c609trlrl c609trlrr
noncomputable def c609trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c609trll c609trlr
noncomputable def c609trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff3ccfcc0ff333fcfc3f30f3cf3cf330fcc33f3
noncomputable def c609trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303cc00ff003c000fcffccfff3fffcf000f
noncomputable def c609trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16371) c609trrll c609trrlr
noncomputable def c609trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0ff0c3c0f0fc3c3f030f3303fcc0f00c3cc30f
noncomputable def c609trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3f3fc3cf33f3fcccf3033fc0cf3333cc3cf
noncomputable def c609trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249615) c609trrrl c609trrrr
noncomputable def c609trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199695) c609trrl c609trrr
noncomputable def c609tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249075) c609trl c609trr
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 7 3 2 0x3f3f30fc300), c609t⟩
theorem c609tllll_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tllll.values = true := by
  decide +kernel
theorem c609tlllr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tlllr.values = true := by
  decide +kernel
theorem c609tlll_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248880) c609tllll c609tlllr (by decide +kernel) c609tllll_closed c609tlllr_closed
theorem c609tllrl_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tllrl.values = true := by
  decide +kernel
theorem c609tllrr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tllrr.values = true := by
  decide +kernel
theorem c609tllr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c609tllrl c609tllrr (by decide +kernel) c609tllrl_closed c609tllrr_closed
theorem c609tll_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212784) c609tlll c609tllr (by decide +kernel) c609tlll_closed c609tllr_closed
theorem c609tlrll_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tlrll.values = true := by
  decide +kernel
theorem c609tlrlr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tlrlr.values = true := by
  decide +kernel
theorem c609tlrl_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245965) c609tlrll c609tlrlr (by decide +kernel) c609tlrll_closed c609tlrlr_closed
theorem c609tlrrl_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tlrrl.values = true := by
  decide +kernel
theorem c609tlrrr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tlrrr.values = true := by
  decide +kernel
theorem c609tlrr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c609tlrrl c609tlrrr (by decide +kernel) c609tlrrl_closed c609tlrrr_closed
theorem c609tlr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c609tlrl c609tlrr (by decide +kernel) c609tlrl_closed c609tlrr_closed
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c609tll c609tlr (by decide +kernel) c609tll_closed c609tlr_closed
theorem c609trlll_closed : every (GhostNGram.checkLocal c609M c609S 2) c609trlll.values = true := by
  decide +kernel
theorem c609trllr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609trllr.values = true := by
  decide +kernel
theorem c609trll_closed : every (GhostNGram.checkLocal c609M c609S 2) c609trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3134) c609trlll c609trllr (by decide +kernel) c609trlll_closed c609trllr_closed
theorem c609trlrl_closed : every (GhostNGram.checkLocal c609M c609S 2) c609trlrl.values = true := by
  decide +kernel
theorem c609trlrr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609trlrr.values = true := by
  decide +kernel
theorem c609trlr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249651) c609trlrl c609trlrr (by decide +kernel) c609trlrl_closed c609trlrr_closed
theorem c609trl_closed : every (GhostNGram.checkLocal c609M c609S 2) c609trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c609trll c609trlr (by decide +kernel) c609trll_closed c609trlr_closed
theorem c609trrll_closed : every (GhostNGram.checkLocal c609M c609S 2) c609trrll.values = true := by
  decide +kernel
theorem c609trrlr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609trrlr.values = true := by
  decide +kernel
theorem c609trrl_closed : every (GhostNGram.checkLocal c609M c609S 2) c609trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16371) c609trrll c609trrlr (by decide +kernel) c609trrll_closed c609trrlr_closed
theorem c609trrrl_closed : every (GhostNGram.checkLocal c609M c609S 2) c609trrrl.values = true := by
  decide +kernel
theorem c609trrrr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609trrrr.values = true := by
  decide +kernel
theorem c609trrr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249615) c609trrrl c609trrrr (by decide +kernel) c609trrrl_closed c609trrrr_closed
theorem c609trr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199695) c609trrl c609trrr (by decide +kernel) c609trrl_closed c609trrr_closed
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 2) c609tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249075) c609trl c609trr (by decide +kernel) c609trl_closed c609trr_closed
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 2) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 21311713217
noncomputable def c610tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33001003043ff0cffc0fff03cfc00ff0000c033f0ccfc0cff0
noncomputable def c610tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff34cfcd0ff373fcd0cf34f3cd0ff073fc10c0340fcd
noncomputable def c610tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c610tll c610tlr
noncomputable def c610trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcccffe300cc00f300ff8c3fe0c3cb30f2000f80ffe
noncomputable def c610trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3ffc0fffc3ffccfffc0ffcc3ff303ffc0ff00fffc3ff
noncomputable def c610tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212979) c610trl c610trr
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0xfcc3300), c610t⟩
theorem c610tll_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tll.values = true := by
  decide +kernel
theorem c610tlr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tlr.values = true := by
  decide +kernel
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c610tll c610tlr (by decide +kernel) c610tll_closed c610tlr_closed
theorem c610trl_closed : every (GhostNGram.checkLocal c610M c610S 2) c610trl.values = true := by
  decide +kernel
theorem c610trr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610trr.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 2) c610tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212979) c610trl c610trr (by decide +kernel) c610trl_closed c610trr_closed
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 2) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 830129297
noncomputable def c611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc0200f80330304c0d00c000c3007002
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c611t⟩
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  decide +kernel
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 830609297
noncomputable def c612tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf030300ccc0300c0c0ccc33330000c3303000cc0000c
noncomputable def c612tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300d033043cc1cf30430c10c00730010030730c1
noncomputable def c612tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211980) c612tll c612tlr
noncomputable def c612trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cf8003e300f8033e03334cccd0cc34f30d30334c032
noncomputable def c612trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf3cc3cc0cf30f3cc00f3300cc033330ccc30f3
noncomputable def c612tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c612trl c612trr
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c612t⟩
theorem c612tll_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tll.values = true := by
  decide +kernel
theorem c612tlr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tlr.values = true := by
  decide +kernel
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211980) c612tll c612tlr (by decide +kernel) c612tll_closed c612tlr_closed
theorem c612trl_closed : every (GhostNGram.checkLocal c612M c612S 2) c612trl.values = true := by
  decide +kernel
theorem c612trr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612trr.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c612trl c612trr (by decide +kernel) c612trl_closed c612trr_closed
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 2) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 831729297
noncomputable def c613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f300cc0f300fb03233c83fe33340c1303430c00c000c3004fcd
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c613t⟩
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  decide +kernel
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 829009397
noncomputable def c614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cfc3303cf03300f803330ccc0d03070c13004030003300cf007002
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c614t⟩
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  decide +kernel
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 829809397
noncomputable def c615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d3004f010304f3000c0c300cc000c
noncomputable def c615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc33e00cf0c20337002cc0803e
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c615t⟩
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tl.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tr.values = true := by
  decide +kernel
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 830129397
noncomputable def c616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc0200f80330304c0d00c000c3007002
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c616t⟩
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  decide +kernel
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 830609397
noncomputable def c617tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f0cccc03f30cfcc00330000c33030cf0c03330
noncomputable def c617tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300d0f00400c1033040c0cccfc33ff0000303001
noncomputable def c617tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c617tll c617tlr
noncomputable def c617trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc3230f34cfcd300c80ccd0cc343f0d30334cccd
noncomputable def c617trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc0033003cc033e33cc8003e030f80f3e
noncomputable def c617tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c617trl c617trr
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15373) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c617t⟩
theorem c617tll_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tll.values = true := by
  decide +kernel
theorem c617tlr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tlr.values = true := by
  decide +kernel
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c617tll c617tlr (by decide +kernel) c617tll_closed c617tlr_closed
theorem c617trl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trl.values = true := by
  decide +kernel
theorem c617trr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trr.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c617trl c617trr (by decide +kernel) c617trl_closed c617trr_closed
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 2) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15373) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 831409397
noncomputable def c618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d3004f010304ff000c033033c000c
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf300f833e00cf0f20f37032cccb3f2
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c618t⟩
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tl.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 831729397
noncomputable def c619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcdc0c8c0d3c34ccd3004f0100c000c0c300c1
noncomputable def c619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fe00cc0f33fc803ec3c8cf2cfc833e
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c619t⟩
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tl.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tr.values = true := by
  decide +kernel
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 830129457
noncomputable def c620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c008c0200f80c100c003c3004c0d
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c620t⟩
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  decide +kernel
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 830609477
noncomputable def c621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304f3cfcf3c3c00c3c3000f033c
noncomputable def c621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcf200fbc323337ccd30c8cf2
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c621t⟩
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tl.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tr.values = true := by
  decide +kernel
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 830609497
noncomputable def c622tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc3cff0f0f03cfc0f03c3cfccc0003c000c330303ccc0303c
noncomputable def c622tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c037f0c1ff304300d3c007f0010ccf0f33cfccf000c1
noncomputable def c622tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 828) c622tll c622tlr
noncomputable def c622trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c33e0c0cfc032000fbc03e0f334fccd3cc37f30df0337fccd
noncomputable def c622trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3cff0f30f3ccfcf3003cc30f3fc0ccf333fccccf0f3
noncomputable def c622tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c622trl c622trr
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x3f3c3f00), c622t⟩
theorem c622tll_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tll.values = true := by
  decide +kernel
theorem c622tlr_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tlr.values = true := by
  decide +kernel
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 828) c622tll c622tlr (by decide +kernel) c622tll_closed c622tlr_closed
theorem c622trl_closed : every (GhostNGram.checkLocal c622M c622S 2) c622trl.values = true := by
  decide +kernel
theorem c622trr_closed : every (GhostNGram.checkLocal c622M c622S 2) c622trr.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c622trl c622trr (by decide +kernel) c622trl_closed c622trr_closed
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 2) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 830289577
noncomputable def c623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc34c0df034f0d0cf00c100c003c30f0cc1
noncomputable def c623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc33303cccf30cfb33e030803ec0f80fe
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c623t⟩
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tl.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tr.values = true := by
  decide +kernel
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 830617297
noncomputable def c624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30400dcc04f0103070013004c0c00c0c300004301
noncomputable def c624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cf0f200fb03300cb03230340cdc3340f2
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c624t⟩
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tl.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tr.values = true := by
  decide +kernel
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 830617477
noncomputable def c625tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xeada769b0aa6b665a6c00ead9969b0aa6b69da6c2a9a80769b000000000602a938000180aa6a00012300ea80769b0
noncomputable def c625tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x31a20103ab69d933004a80009e00000000c8040ead9964ccaa6a01d93300ea80764ccaa6b6659332a9ada764cc
noncomputable def c625tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62948115660) c625tlll c625tllr
noncomputable def c625tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x88000c2d03ab6659896a9ada7662503ab69d98940ea80766254d52000ec75d548003b1daa6a01d9896a9ad996625
noncomputable def c625tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1ccb32d55354b2ccb557552cb32d55d548eccb55000169d9ce40000018d454d523b32d540070eccb55
noncomputable def c625tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 93939513) c625tlrl c625tlrr
noncomputable def c625tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2582289) c625tll c625tlr
noncomputable def c625trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x732d3b55001c3b4ed55354b2d3b557552cb4ed553548ed3b5575533b32d540074eccb550008004ed55d548ed3b55
noncomputable def c625trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d548eccada4d52000eb69d548003ada4d523b32b69d54800038275533b4ed540074ed3b554d520000e08002000058e
noncomputable def c625trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328435510101) c625trll c625trlr
noncomputable def c625trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d548ed3ada001d3b32b680070013ada4d523b4eb69354ceccada4d52cb32b69d54b2ccada001ccb32b69d54ceccada
noncomputable def c625trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2e24c0074ed3ada00080062ba9354ced3ada4d52cb4eb69d54b2d3ada001ccb4eb69d54ced3ada
noncomputable def c625trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1894595290) c625trrl c625trrr
noncomputable def c625tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1894566618) c625trl c625trr
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328435481429) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x18b4ed665803b4ed365a63b4c009cecc65983b300018000), (unpackWindows 7 3 5 0x756a9a800e75529aa40020000), c625t⟩
theorem c625tlll_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tlll.values = true := by
  decide +kernel
theorem c625tllr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tllr.values = true := by
  decide +kernel
theorem c625tll_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62948115660) c625tlll c625tllr (by decide +kernel) c625tlll_closed c625tllr_closed
theorem c625tlrl_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tlrl.values = true := by
  decide +kernel
theorem c625tlrr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tlrr.values = true := by
  decide +kernel
theorem c625tlr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 93939513) c625tlrl c625tlrr (by decide +kernel) c625tlrl_closed c625tlrr_closed
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2582289) c625tll c625tlr (by decide +kernel) c625tll_closed c625tlr_closed
theorem c625trll_closed : every (GhostNGram.checkLocal c625M c625S 2) c625trll.values = true := by
  decide +kernel
theorem c625trlr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625trlr.values = true := by
  decide +kernel
theorem c625trl_closed : every (GhostNGram.checkLocal c625M c625S 2) c625trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328435510101) c625trll c625trlr (by decide +kernel) c625trll_closed c625trlr_closed
theorem c625trrl_closed : every (GhostNGram.checkLocal c625M c625S 2) c625trrl.values = true := by
  decide +kernel
theorem c625trrr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625trrr.values = true := by
  decide +kernel
theorem c625trr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1894595290) c625trrl c625trrr (by decide +kernel) c625trrl_closed c625trrr_closed
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1894566618) c625trl c625trr (by decide +kernel) c625trl_closed c625trr_closed
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 2) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328435481429) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 830617497
noncomputable def c626tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc1c304f010c07301fc070013004c3c00c0c300007c01
noncomputable def c626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3c3c803ef0cc032c0c80cdc034c0dc3340f2
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c626t⟩
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tl.values = true := by
  decide +kernel
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tr.values = true := by
  decide +kernel
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 3390633217
noncomputable def c627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cd00cbc0df304c0d03340c1c30400100c0c30c004cc1
noncomputable def c627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c00f33cfcf3c03ff3303cf333c0f83333ccf0f3
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c627t⟩
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tl.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tr.values = true := by
  decide +kernel
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 4670633217
noncomputable def c628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303200fb0cdf0340cd00c8cc1f3040c100c0c30c304c0d
noncomputable def c628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff3cc00fc03c0f3c3ccf330ccf333fccccf3
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c628t⟩
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tl.values = true := by
  decide +kernel
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tr.values = true := by
  decide +kernel
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 5950633217
noncomputable def c629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfb03ec337c0d0337032f3070c13304c0100c0c300304c0d
noncomputable def c629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c00f33cfcf3c03ff3303cf333c0cc3333ccf0f3
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c629t⟩
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tl.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tr.values = true := by
  decide +kernel
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 9790633217
noncomputable def c630tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1f0040c1c30700100c0c300004c01
noncomputable def c630tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cb0cd00cbc0d003700d30340cd
noncomputable def c630tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c630tll c630tlr
noncomputable def c630trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333ccccc33c0f8033c0cfc33
noncomputable def c630trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f00f303fcf303cf0f333cc00f
noncomputable def c630tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c630trl c630trr
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c630t⟩
theorem c630tll_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tll.values = true := by
  decide +kernel
theorem c630tlr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tlr.values = true := by
  decide +kernel
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c630tll c630tlr (by decide +kernel) c630tll_closed c630tlr_closed
theorem c630trl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630trl.values = true := by
  decide +kernel
theorem c630trr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630trr.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c630trl c630trr (by decide +kernel) c630trl_closed c630trr_closed
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 11070633217
noncomputable def c631t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f33cc00f0ccc03ec0f80f30334c0df0340c100c0c303304032
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c631t⟩
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  decide +kernel
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 12350633217
noncomputable def c632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303ec0c803e0334c0df0370cd33040c1c304c0100c0c30f007cc1
noncomputable def c632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fc03cc0ff3cf0f333cc00ffccf3333ccfc33c0ccc330ccc0f3
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c632t⟩
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tl.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tr.values = true := by
  decide +kernel
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 14908873217
noncomputable def c633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccd0334ccd3034cc13f07c0dffc3cf03fc3c3000c0c3033c00c1
noncomputable def c633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfcf3f00fccf33fccc3f0ccf0fecff803e3f37fcdc0f80f3
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c633t⟩
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tl.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tr.values = true := by
  decide +kernel
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 16190633217
noncomputable def c634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cdc0cbc0df304c0d03340c1c304c0100c0c30f004cc1
noncomputable def c634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc03f33cfcf3c0fff3303cf333c0f83333ccf0f3
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c634t⟩
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tl.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tr.values = true := by
  decide +kernel
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 18750633217
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfb03ec337c0d0337032f3070c13307c0100c0c300304c0d
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0fc03f33cfcf3c0fff3303cf333f0cc3333ccf0f3
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 830169297
noncomputable def c636tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fdcc3f400c10c0f7f03d3c033f00c000c0f030fc0c33001
noncomputable def c636tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cfc033003ccf0f3cc008003efc3f4c0020c00bc03e
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 6 3 2 0xfcfcc3f00), c636t⟩
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tl.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 2) c636tr.values = true := by
  decide +kernel
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 2) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 8508889377
noncomputable def c637tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f033f0cf333f3000c3c300cc3cf0
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0cf8f3e03cc03e3cf4cfd3ff4c3e
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c637t⟩
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tl.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 21308889377
noncomputable def c638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3043c1fc33cccff303f0ffc3f3000c3c30f3c3c0c
noncomputable def c638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc0ff03f83fe03ccc3e0cf8ffd3cf4cfd00f8f3e
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c638t⟩
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tl.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tr.values = true := by
  decide +kernel
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 11068889397
noncomputable def c639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f33f403e03cc0c100c3c30f030c3d
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c639t⟩
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  decide +kernel
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 21308889397
noncomputable def c640tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcccf033f0c03300f000c3c30fcc3cf0
noncomputable def c640tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4f3dfcf4c3d0304cc10f07c3d
noncomputable def c640tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c640tll c640tlr
noncomputable def c640trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf33e03fb03e3ff7ffd00f833e
noncomputable def c640trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f33cfcf30fcfc3f
noncomputable def c640tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c640trl c640trr
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c640t⟩
theorem c640tll_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tll.values = true := by
  decide +kernel
theorem c640tlr_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tlr.values = true := by
  decide +kernel
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c640tll c640tlr (by decide +kernel) c640tll_closed c640tlr_closed
theorem c640trl_closed : every (GhostNGram.checkLocal c640M c640S 1) c640trl.values = true := by
  decide +kernel
theorem c640trr_closed : every (GhostNGram.checkLocal c640M c640S 1) c640trr.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c640trl c640trr (by decide +kernel) c640trl_closed c640trr_closed
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 23868889397
noncomputable def c641t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f330fc03e03f80f30304c3d00c3c30f030cfd
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c641t⟩
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  decide +kernel
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 8508889577
noncomputable def c642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3c3cfcf3cfcfcc3cf000c3c300cc3ff0
noncomputable def c642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccfe3ff80f33ff403e30f4f3d33f433e
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c642t⟩
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tl.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tr.values = true := by
  decide +kernel
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 21308889577
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dfff00c10f07c3c00c3c300fc3cfc
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3ff80f30fcccfe3ff403e03f83fe
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 11068889597
noncomputable def c644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf0f3f3cf3f3cf000c3c30fcc3ff0
noncomputable def c644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0cf80f3333cffd30f4f3d33f403e
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c644t⟩
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tl.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tr.values = true := by
  decide +kernel
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 23868889597
noncomputable def c645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0fcccff0ff8ffd00f80f330f7ffc0307c3c00c3c30f3f0cfd
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c645t⟩
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  decide +kernel
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 829865257
noncomputable def c646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc103070c13307c0c00c30303033001
noncomputable def c646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333cc03ef0f4002f00b03e
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c646t⟩
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tl.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tr.values = true := by
  decide +kernel
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 829865337
noncomputable def c647t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc0200f80c100c000c3030c3d
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c647t⟩
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  decide +kernel
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 829865357
noncomputable def c648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf80f30008c02f0080c100f4c0c00c000c0004c3d
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c648t⟩
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  decide +kernel
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 829865377
noncomputable def c649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf3f00803e03040303030c3d
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c649t⟩
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  decide +kernel
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 8510185217
noncomputable def c650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf0cf803e30f8f3efc08f3df0080c100c033030f7cc2
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c650t⟩
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  decide +kernel
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 11070665217
noncomputable def c651tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03200cc803fd0c0f4f0fd03ff433f00ffc030f0000c3f0300f3c000c1
noncomputable def c651tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf003ccf0cf0333c3cfe0cff8333e000fbf03e0c3f83ffe
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c651t⟩
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 2) c651tl.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 2) c651tr.values = true := by
  decide +kernel
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 2) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 22590665217
noncomputable def c652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ef0fbffd0ff4ffdf0c8c3d33f40c100c3c300f07cfd
noncomputable def c652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffffe03cc3fe33fbcfe3ff83f3
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c652t⟩
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tl.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tr.values = true := by
  decide +kernel
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 25150665217
noncomputable def c653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ef3f4ffdf0c8c3d00c3c300304cfd
noncomputable def c653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc3f3f3fbffe03cccff
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c653t⟩
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tl.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tr.values = true := by
  decide +kernel
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 831465337
noncomputable def c654t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf80f3ffcbf32f3c803e3cf40c130f4ccc00c030c3f33c32
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c654t⟩
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  decide +kernel
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 831465377
noncomputable def c655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e03cfff2fccbcf200f8c3d3cf4fcc00c0ccc0307c32
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c655t⟩
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  decide +kernel
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 8511785217
noncomputable def c656t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3ff80f30cfbff200f8cfefcc8f3df0c80c100c033030f7cf2
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c656t⟩
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  decide +kernel
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 11069873217
noncomputable def c657tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f7f010307cc13cc3f3000c0c30f0c3c01
noncomputable def c657tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c2c008302cc08cfd3cf7f3d03f7cfd
noncomputable def c657tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c657tll c657tlr
noncomputable def c657trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333cfbf3ef0cc33ec0f8c3ef0fb33e
noncomputable def c657trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffc3c0cf333fc0f33cfcf3303cf0f
noncomputable def c657tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c657trl c657trr
noncomputable def c657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c657tl c657tr
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c657t⟩
theorem c657tll_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tll.values = true := by
  decide +kernel
theorem c657tlr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tlr.values = true := by
  decide +kernel
theorem c657tl_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c657tll c657tlr (by decide +kernel) c657tll_closed c657tlr_closed
theorem c657trl_closed : every (GhostNGram.checkLocal c657M c657S 1) c657trl.values = true := by
  decide +kernel
theorem c657trr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657trr.values = true := by
  decide +kernel
theorem c657tr_closed : every (GhostNGram.checkLocal c657M c657S 1) c657tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c657trl c657trr (by decide +kernel) c657trl_closed c657trr_closed
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c657tl c657tr (by decide +kernel) c657tl_closed c657tr_closed
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 23869873217
noncomputable def c658tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f7cc1fc040c1ff04f30fcc3c3000c0c300cc3c01
noncomputable def c658tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0803ecc0b0c20f08ffdfff4cfdfcf40fdf3f7002
noncomputable def c658tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c658tll c658tlr
noncomputable def c658trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3303cfffecff8ffef0cccfef3f80fe0cfb33ec3f83fe
noncomputable def c658trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcffcff0ffcc3ff0fcff3f3cc3f3ffccf3f
noncomputable def c658tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c658trl c658trr
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c658t⟩
theorem c658tll_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tll.values = true := by
  decide +kernel
theorem c658tlr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tlr.values = true := by
  decide +kernel
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c658tll c658tlr (by decide +kernel) c658tll_closed c658tlr_closed
theorem c658trl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658trl.values = true := by
  decide +kernel
theorem c658trr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658trr.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c658trl c658trr (by decide +kernel) c658trl_closed c658trr_closed
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 11070673217
noncomputable def c659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd30f7c3d03f40c100c0c30f0070c1
noncomputable def c659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303ccf3f3cc0f300fb03ef0cf0f3
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c659t⟩
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tl.values = true := by
  decide +kernel
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tr.values = true := by
  decide +kernel
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 25150673217
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33c0c803e3ff4cfdf3f7ffd03f70c130f7c0100c0c3003070fd
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3fff0ffff330ff3f3c3cc3f33fcc0ff
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 11071473217
noncomputable def c661tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc130f7cc1fc040c10f04ff0ffc0cf000c00f0f3c3c01
noncomputable def c661tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cb3f2c0c8332ccc83fd3ff4cfd3cf7f3df3f7ffd
noncomputable def c661tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c661tll c661tlr
noncomputable def c661trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33fccc3fe03fb0fecffb33e3cfbc3ec0f8c3e0cfbf3e
noncomputable def c661trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf033cccff33fff3f03c3f333cfcf33fcff0f
noncomputable def c661tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c661trl c661trr
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c661t⟩
theorem c661tll_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tll.values = true := by
  decide +kernel
theorem c661tlr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tlr.values = true := by
  decide +kernel
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c661tll c661tlr (by decide +kernel) c661tll_closed c661tlr_closed
theorem c661trl_closed : every (GhostNGram.checkLocal c661M c661S 1) c661trl.values = true := by
  decide +kernel
theorem c661trr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661trr.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c661trl c661trr (by decide +kernel) c661trl_closed c661trr_closed
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 17471473217
noncomputable def c662t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0f333ffc3ec0c803ef0ccffd30f43fdf00403033c3cf00307ffd
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c662t⟩
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  decide +kernel
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 23871473217
noncomputable def c663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ec0c83f23ff4cfd0ff7ffd0f07c010307cf000c0cf00fc0c3d
noncomputable def c663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff03cfffef0cc3fe33fbcfe3ff83f3
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c663t⟩
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tl.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tr.values = true := by
  decide +kernel
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 14908929297
noncomputable def c664tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22e4dd775b8052375dd6e014880775b84b9201dd6e22e480775b84b9375dd6e00000013a3400003bce8d22e48000180000000006012e48000180052200006000002ef3a34
noncomputable def c664tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xeeb2010000bbac804148aeeb75c4b92bbadd722e4aeeb75c0000000c8052e48eeb75c8b923badd722e4800375c000175dd7412e4800375c0522000dd701488eeb75c
noncomputable def c664tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 488912) c664tll c664tlr
noncomputable def c664trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2000038e000801dceb800a0eebbc5a45cbbaee9400a0003bc50028bbaef15c970eebba5a45c3baee95c970003ba5001a01de674006dd7799da45c000ee95c972eebba5
noncomputable def c664trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2801de33c00a5d778cf725d75dd2be9175d774af0028000233c0002ee7693725c01dd2bc0000007693725c000123e917000048f00003b9da4e91700774af
noncomputable def c664tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 634876846) c664trl c664trr
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1744832925) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2ebb80775dd63bac0018000), (unpackWindows 7 3 5 0x50148d22e725d17252e48000), c664t⟩
theorem c664tll_closed : every (GhostNGram.checkLocal c664M c664S 2) c664tll.values = true := by
  decide +kernel
theorem c664tlr_closed : every (GhostNGram.checkLocal c664M c664S 2) c664tlr.values = true := by
  decide +kernel
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 2) c664tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 488912) c664tll c664tlr (by decide +kernel) c664tll_closed c664tlr_closed
theorem c664trl_closed : every (GhostNGram.checkLocal c664M c664S 2) c664trl.values = true := by
  decide +kernel
theorem c664trr_closed : every (GhostNGram.checkLocal c664M c664S 2) c664trr.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 2) c664tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 634876846) c664trl c664trr (by decide +kernel) c664trl_closed c664trr_closed
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 2) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1744832925) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 829569377
noncomputable def c665t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30c0803e03040300330c3d
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c665t⟩
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  decide +kernel
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 830849377
noncomputable def c666t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cf33e03cf03e0cc803e0cf8f3d30f7c3d03040300330ccc3307f3d
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c666t⟩
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  decide +kernel
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 831169377
noncomputable def c667t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf333cc03efcf43320cf8c3df0f4ccc00c00cc0304f3d
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c667t⟩
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  decide +kernel
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 2108929397
noncomputable def c668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4cfd3f04cc10f04c3d3f30ccc0f303f000c00f003300c1
noncomputable def c668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcc30f33cc33303cc3f30ff80fec3f803e3ff7ffdc0fb3fe
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c668t⟩
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tl.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tr.values = true := by
  decide +kernel
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 3388929397
noncomputable def c669t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf30c3c33300fb03e03cccc130f4ccc00c00cc0307c3d
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c669t⟩
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  decide +kernel
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 5948929397
noncomputable def c670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf30c3c33300fb03e03cccc130f4ccc00c00cc0307c3d
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c670t⟩
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  decide +kernel
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 8508929397
noncomputable def c671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf4c3df0f40c100c00cc3330cc1
noncomputable def c671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c0f333cf33e00fb03e0cf8333
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c671t⟩
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tl.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tr.values = true := by
  decide +kernel
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 14908929397
noncomputable def c672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd30f7c3d0f040c13304fc10f300cc33303f000c0cf03fc0fcc
noncomputable def c672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0fccff303cf3fe0ccccf3c3fb03e03fbffd0ff4ffd00f83fe
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c672t⟩
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tl.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tr.values = true := by
  decide +kernel
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 16188929397
noncomputable def c673t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf30cfc33300fb03e03cccc130f4ccc00c00cc0307c3d
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c673t⟩
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  decide +kernel
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 18748929397
noncomputable def c674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf30cfc33300fb03e03cccc130f4ccc00c00cc0307c3d
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c674t⟩
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  decide +kernel
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 21308929397
noncomputable def c675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f7f3d33f7c3d3f04c3d3cf4cc13f300c1333003003c00cc0f303c1
noncomputable def c675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f0fccff303cf3fe0ccccf3c3fb33e03fb03efff403e0cf83fe
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c675t⟩
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tl.values = true := by
  decide +kernel
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tr.values = true := by
  decide +kernel
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 22588929397
noncomputable def c676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf4c3df0f40c100c00cc3330cc1
noncomputable def c676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0f333cf33e00fb03e0cf8333
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c676t⟩
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tl.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tr.values = true := by
  decide +kernel
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 25148929397
noncomputable def c677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf4c3df0f40c100c00cc3330cc1
noncomputable def c677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0f333cf33e00fb03e0cf8333
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c677t⟩
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tl.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tr.values = true := by
  decide +kernel
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 830369577
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd3f04c3df0f4ffc0304cfc00c00fc0ff0cc1
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccff30ccc0f333cf0fe0ff803efff43c2c0fb3fe
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 5950713217
noncomputable def c679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c803ec3f4cfdf3f70c130f4c0100c0c3003040fd
noncomputable def c679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3c0cfc33c3cfcfccff303cf0f30fcc00f
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c679t⟩
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tl.values = true := by
  decide +kernel
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tr.values = true := by
  decide +kernel
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 18750713217
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cc0f3c0c8cfdf3f403e03f70c130f7c0100c0c3003070fd
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff03fcc3ff0fcff30fcf3f3ffcf0ff
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 3454633217
noncomputable def c681t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c0cf30f803303ccccd30c80c100c3c30003403e
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c681t⟩
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  decide +kernel
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 6014625217
noncomputable def c682t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333c030f0033c0cf3000cc00f30003c033e000f8303e0c33400303c0c000c10c0c8333e
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c682t⟩
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 2) c682t.values = true := by
  decide +kernel
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 6014633217
noncomputable def c683t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c0cf00cc0f3003cc3200f80c100c3c303334c3e
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c683t⟩
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  decide +kernel
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 6014697217
noncomputable def c684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e0ff4c3200f83c100c3c300304cfd
noncomputable def c684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fcc00f033c03333f83fe3ff80f3
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c684t⟩
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tl.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tr.values = true := by
  decide +kernel
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 6014705217
noncomputable def c685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c00f033c0f33ff80330fcccfe00f8c3e33f4030f0c00c130c83fe
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c685t⟩
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  decide +kernel
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 6014713217
noncomputable def c686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf00cc0f3003cc3200f80c100c3c3033f4c3e
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c686t⟩
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  decide +kernel
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 9852961257
noncomputable def c687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3033c0c200f8c3e0c040c100c000c0004002
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c687t⟩
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  decide +kernel
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 9852961457
noncomputable def c688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304f01030430100c003c3007301
noncomputable def c688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f0f3033cc3e030b0c200f80f3
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c688t⟩
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tl.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tr.values = true := by
  decide +kernel
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 9853129217
noncomputable def c689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f8c3e03cc00d00c030103040c2
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c689t⟩
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  decide +kernel
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 9853441217
noncomputable def c690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30080c1c3040020c0730100c0001c004f01
noncomputable def c690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f0f3003c0cf00cf033c30803e30f80f3
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c690t⟩
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tl.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tr.values = true := by
  decide +kernel
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 9854561337
noncomputable def c691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c03e30f80f30c040c100c000c30300f2
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c691t⟩
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  decide +kernel
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 9854561377
noncomputable def c692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f8c3e03cc0c100c0c0c0c040f2
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c692t⟩
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  decide +kernel
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 9854561537
noncomputable def c693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c103c8ffc0c040c103f0cfc00c03f030f03fc
noncomputable def c693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c0f30fcc0cf33f83fe00f8c3e03f8ffe
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c693t⟩
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tl.values = true := by
  decide +kernel
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tr.values = true := by
  decide +kernel
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 9854561577
noncomputable def c694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e03040f20fc8ffc00c0c3c33f0301
noncomputable def c694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033cffe03f8cfe0ff80f3
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c694t⟩
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tl.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tr.values = true := by
  decide +kernel
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 9854561597
noncomputable def c695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f8c3e03cc0c100c0c3c0c040f2
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c695t⟩
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  decide +kernel
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 9854881217
noncomputable def c696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3e03cc0f200c0301030403e
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c696t⟩
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  decide +kernel
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 9855089217
noncomputable def c697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc3e03ccc0f00340f200c0301030403e
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c697t⟩
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  decide +kernel
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 9855169217
noncomputable def c698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f833e03c83f200f83c100f430100c00f0030433d
noncomputable def c698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf3c3c0cf333c0f30fcc3fe03f8cfe3ff8c0f
noncomputable def c698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c698tl c698tr
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c698t⟩
theorem c698tl_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tl.values = true := by
  decide +kernel
theorem c698tr_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tr.values = true := by
  decide +kernel
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c698tl c698tr (by decide +kernel) c698tl_closed c698tr_closed
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 11133121217
noncomputable def c699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30f80f30c08030030403e
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c699t⟩
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  decide +kernel
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 11134577217
noncomputable def c700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf00f80320cc8c3e03340c10034cf000c0c3000043cd
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c700t⟩
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  decide +kernel
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 11134657217
noncomputable def c701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdc3f7c3d03f4cfdc307c010304cf000c0c30f3c0c3d
noncomputable def c701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33c0f300f8c3ec3cf3323ccb0323ff7ffd0ccbf32
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c701t⟩
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tl.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tr.values = true := by
  decide +kernel
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 11134721217
noncomputable def c702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333ccf3033ff3eccf8f3e03cfc3ec0f8c3e0cc80300304cc100f833e
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c702t⟩
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  decide +kernel
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 12412961257
noncomputable def c703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3e0008cc2f3080c100c300c00070c1
noncomputable def c703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f0f3033ff330ccf3333ccc0f3
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c703t⟩
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tl.values = true := by
  decide +kernel
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tr.values = true := by
  decide +kernel
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 12412961457
noncomputable def c704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ec008cc2f3080c100c303c30070c1
noncomputable def c704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f0f3033ff330ccf3333ccc0f3
noncomputable def c704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c704tl c704tr
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c704t⟩
theorem c704tl_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tl.values = true := by
  decide +kernel
theorem c704tr_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tr.values = true := by
  decide +kernel
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c704tl c704tr (by decide +kernel) c704tl_closed c704tr_closed
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 12413129217
noncomputable def c705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33f0f3033ff33ccccf3303ccc3ef30803ec03403003070c13308333
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c705t⟩
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  decide +kernel
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 12413169217
noncomputable def c706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf0ccc0f30cf803e30f8f3e033700dcc3433000c0c300304cc2
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c706t⟩
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  decide +kernel
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 12413249217
noncomputable def c707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd330b03dc3f43fd3fc00c100c0cf00fc03c1
noncomputable def c707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c33303cc3f333f83fe00f8c3e03f8ffe
noncomputable def c707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c707tl c707tr
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c707t⟩
theorem c707tl_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tl.values = true := by
  decide +kernel
theorem c707tr_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tr.values = true := by
  decide +kernel
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c707tl c707tr (by decide +kernel) c707tl_closed c707tr_closed
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 12414561337
noncomputable def c708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3033c03e30f8333f0300c100c000c3030cf2
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c708t⟩
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  decide +kernel
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 12414561377
noncomputable def c709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f833303cccf200c3c0c030403e
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c709t⟩
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  decide +kernel
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 12414561537
noncomputable def c710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c133c8ffcfff00c133f3cfc00c03f0f0f03fc
noncomputable def c710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c33303cc3f333f83fe00f8c3e03f8ffe
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c710t⟩
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tl.values = true := by
  decide +kernel
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tr.values = true := by
  decide +kernel
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 12414561577
noncomputable def c711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf03cc0cf3ff8c3e33f83333fc80c133cbcfc00c3c3cfff003e
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c711t⟩
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  decide +kernel
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 12414729217
noncomputable def c712tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcdb2000d90407c8274b39cdb209d2ce407c80036410000000c80407cd1d4b3900000000600f980000180b660000060336cd1d4b39
noncomputable def c712tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb658000123b36c8013b5100080001238f96000048ecaf33a3ad4736cce8eb51cdb200021372bcba8eb51cdb2ea3ad472bc8013b51
noncomputable def c712tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33420216397) c712tlll c712tllr
noncomputable def c712tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb65609d32ead9b51d4cba3e5609d32e97958274cba5e5747532ead95d1d4cba3e56000269ad9580009a63e5747532e979b51d4cba
noncomputable def c712tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3e6d3a3b348f9b3a8ecd2b66cea3b348003ce8ecd25e6c000273ad9b00009ceb66c09d32e979580009ceb6560002738003ba8ecd2
noncomputable def c712tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1622158036154) c712tlrl c712tlrr
noncomputable def c712tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1476397478) c712tll c712tlr
noncomputable def c712trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcaf2ea3a8bc0003a8ea1f00013a3a87c07cba8ea2f00014750e0c0000274383000e004f348f9b0013cd2b66c004f3480000009593
noncomputable def c712trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1f2ea3976f36c8013a2f01f200256cf36c80095b30000004e8bc07c8013a2f01f33a3a8bf2bcce8ea2fcdb33a3a8bf2bc8013a2f
noncomputable def c712trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3533879962159) c712trll c712trlr
noncomputable def c712trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb6574751d9c003d1d47673e574751d9d795d1d4767cdb33a3976f2bc80135dbcdb2ea3976c07cce8e5dbcaf33a3976f36c80135db
noncomputable def c712trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d9b0274767b65609d1d9cf9b02747675e6c09d1d9cf9582747675e6d4751d9ed9b51d4767000e09d1d9d7958274767
noncomputable def c712trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1072485451623) c712trrl c712trrr
noncomputable def c712tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3486635320795) c712trl c712trr
noncomputable def c712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3134066322642) c712tl c712tr
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x13a51d400273a39d470000), (unpackWindows 11 3 5 0x19b672bc80f9b66cbcd8f9b5b2b5e567cac0038000), c712t⟩
theorem c712tlll_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tlll.values = true := by
  decide +kernel
theorem c712tllr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tllr.values = true := by
  decide +kernel
theorem c712tll_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33420216397) c712tlll c712tllr (by decide +kernel) c712tlll_closed c712tllr_closed
theorem c712tlrl_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tlrl.values = true := by
  decide +kernel
theorem c712tlrr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tlrr.values = true := by
  decide +kernel
theorem c712tlr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1622158036154) c712tlrl c712tlrr (by decide +kernel) c712tlrl_closed c712tlrr_closed
theorem c712tl_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1476397478) c712tll c712tlr (by decide +kernel) c712tll_closed c712tlr_closed
theorem c712trll_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trll.values = true := by
  decide +kernel
theorem c712trlr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trlr.values = true := by
  decide +kernel
theorem c712trl_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3533879962159) c712trll c712trlr (by decide +kernel) c712trll_closed c712trlr_closed
theorem c712trrl_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trrl.values = true := by
  decide +kernel
theorem c712trrr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trrr.values = true := by
  decide +kernel
theorem c712trr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1072485451623) c712trrl c712trrr (by decide +kernel) c712trrl_closed c712trrr_closed
theorem c712tr_closed : every (GhostNGram.checkLocal c712M c712S 2) c712tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3486635320795) c712trl c712trr (by decide +kernel) c712trl_closed c712trr_closed
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 2) c712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3134066322642) c712tl c712tr (by decide +kernel) c712tl_closed c712tr_closed
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part124
