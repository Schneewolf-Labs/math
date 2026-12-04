import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c473M : Machine 4 := unpackMachine4 714853397
noncomputable def c473tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24ac8291ba892a40a46ea32a90291ba82ab20a46ea000002917140000000060000046f1180000116ec600aa90291ba8
noncomputable def c473tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x120a45ae24acc6f1ba8cab31bc6ea32a946f1ba8000b1bc6ea0aa946f1ba892a51bc6ea0aacc6f1ba8
noncomputable def c473tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3482281647016) c473tlll c473tllr
noncomputable def c473tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15548df3255250014cc956540053324000522dda50001788ca040003763281000178de2540028006ca9
noncomputable def c473tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15548de39552500148e5565400523955955e37cc9565548df3240555e37cc9549578df32400280148e5
noncomputable def c473tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453127335113) c473tlrl c473tlrr
noncomputable def c473tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c473tll c473tlr
noncomputable def c473trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5c8000a1a000a0001438002c6f150e000b16ed4395955e378e5565548de3940555e378e5549578de3940550000302
noncomputable def c473trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x565578de5180555e37946549578de5195255237946549400525195950014946015548de5195955237946
noncomputable def c473trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732563051830) c473trll c473trlr
noncomputable def c473trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x92b20a4557b2a9029155e2ab20a45578aa9029155ecaa4000294a4ac8000a52cab2000294a4a9029155e
noncomputable def c473trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x148b920f2acc6f155e015548b65b8aacc6f155e2aa51bc557a4a946f155ecaa51bc557a4acc6f155e
noncomputable def c473trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3482281645406) c473trrl c473trrr
noncomputable def c473tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2519266757202) c473trl c473trr
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453127334117) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x8b7778de91b80148de20a469168000), (unpackWindows 11 3 5 0x195664ac9559caa52548aa92b2a549402a80028000), c473t⟩
theorem c473tlll_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tlll.values = true := by
  decide +kernel
theorem c473tllr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tllr.values = true := by
  decide +kernel
theorem c473tll_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3482281647016) c473tlll c473tllr (by decide +kernel) c473tlll_closed c473tllr_closed
theorem c473tlrl_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tlrl.values = true := by
  decide +kernel
theorem c473tlrr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tlrr.values = true := by
  decide +kernel
theorem c473tlr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453127335113) c473tlrl c473tlrr (by decide +kernel) c473tlrl_closed c473tlrr_closed
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c473tll c473tlr (by decide +kernel) c473tll_closed c473tlr_closed
theorem c473trll_closed : every (GhostNGram.checkLocal c473M c473S 2) c473trll.values = true := by
  decide +kernel
theorem c473trlr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473trlr.values = true := by
  decide +kernel
theorem c473trl_closed : every (GhostNGram.checkLocal c473M c473S 2) c473trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732563051830) c473trll c473trlr (by decide +kernel) c473trll_closed c473trlr_closed
theorem c473trrl_closed : every (GhostNGram.checkLocal c473M c473S 2) c473trrl.values = true := by
  decide +kernel
theorem c473trrr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473trrr.values = true := by
  decide +kernel
theorem c473trr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3482281645406) c473trrl c473trrr (by decide +kernel) c473trrl_closed c473trrr_closed
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 2) c473tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2519266757202) c473trl c473trr (by decide +kernel) c473trl_closed c473trr_closed
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 2) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453127334117) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 842853397
noncomputable def c474tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaa94691ba892a51a46ea32ac8291ba82ab20a46ea24ac8291ba8000b1a46ea0aa90291ba892a40a46ea0000459b1800000000060000046f118000000a45c532a90291ba8
noncomputable def c474tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca040005e232812ab31bc6ea24acc6f1ba8cab31bc6ea0aa946f1ba892a51bc6ea32acc691ba82ab31a46ea24acc691ba8000b1bc6ea32a946f1ba8
noncomputable def c474tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3481413426088) c474tlll c474tllr
noncomputable def c474tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x15955237cc9015578df3240555237cc9549548d33255955234cc9549548df3255250014cc956540053324000522cda5000148de2540005e37895000a001b2a40555234cc9
noncomputable def c474tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15578de3955255e378e5015548de39552552378e5565548de39405552348e5549548d239552500148e5565578df32400280148e55654005239559552348e5
noncomputable def c474tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453139918025) c474tlrl c474tlrr
noncomputable def c474tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53883521) c474tll c474tlr
noncomputable def c474trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x15255234946565548d2519525001494600120a458e8004c69163a5654005251805c8000a1a2aa40a468c8002c6f150e01540000c08002800050e000b166d438aa94691a32
noncomputable def c474trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcaa40a46948aac8291a5292b2000294b2ac8000a5292a40a469495955e3794692a400029480555e37946549548de5195955237946549578de51b2a90000a52
noncomputable def c474trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22903224646) c474trll c474trlr
noncomputable def c474trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32ac829155e2aa51a45578aac829155e92a40a4557b2a9029155e92b20a4557a4acc691a52cab31a4694b2a94691a52cab20a4694a4a94691a522ab31a46948aa9029155e
noncomputable def c474trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15548b25b8000522e4832ab31bc557a4acc6f155ecab31bc5578aa946f155e92a51bc557a4acc69155ecaa51a45578aacc69155ecab31a4557b2a946f155e
noncomputable def c474trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2519340750174) c474trrl c474trrr
noncomputable def c474tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2520208972370) c474trl c474trr
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1483204688101) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x22cdde37a46f48d000a46f18d220a469160000), (unpackWindows 11 3 5 0x195664ac9559caa52548aa92b2a549402a80028000), c474t⟩
theorem c474tlll_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tlll.values = true := by
  decide +kernel
theorem c474tllr_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tllr.values = true := by
  decide +kernel
theorem c474tll_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3481413426088) c474tlll c474tllr (by decide +kernel) c474tlll_closed c474tllr_closed
theorem c474tlrl_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tlrl.values = true := by
  decide +kernel
theorem c474tlrr_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tlrr.values = true := by
  decide +kernel
theorem c474tlr_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453139918025) c474tlrl c474tlrr (by decide +kernel) c474tlrl_closed c474tlrr_closed
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53883521) c474tll c474tlr (by decide +kernel) c474tll_closed c474tlr_closed
theorem c474trll_closed : every (GhostNGram.checkLocal c474M c474S 2) c474trll.values = true := by
  decide +kernel
theorem c474trlr_closed : every (GhostNGram.checkLocal c474M c474S 2) c474trlr.values = true := by
  decide +kernel
theorem c474trl_closed : every (GhostNGram.checkLocal c474M c474S 2) c474trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22903224646) c474trll c474trlr (by decide +kernel) c474trll_closed c474trlr_closed
theorem c474trrl_closed : every (GhostNGram.checkLocal c474M c474S 2) c474trrl.values = true := by
  decide +kernel
theorem c474trrr_closed : every (GhostNGram.checkLocal c474M c474S 2) c474trrr.values = true := by
  decide +kernel
theorem c474trr_closed : every (GhostNGram.checkLocal c474M c474S 2) c474trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2519340750174) c474trrl c474trrr (by decide +kernel) c474trrl_closed c474trrr_closed
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2520208972370) c474trl c474trr (by decide +kernel) c474trl_closed c474trr_closed
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 2) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1483204688101) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 1034853397
noncomputable def c475tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaa94691ba892a51a46ea32ac8291ba82ab20a46ea24ac8291ba8000b1a46ea0aa90291ba892a40a46ea000046f11800000000060000045c918000000a45c532a90291ba8
noncomputable def c475tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca0400039232812ab31bc6ea24acc6f1ba8cab31bc6ea0aa946f1ba892a51bc6ea32acc691ba82ab31a46ea24acc691ba8000b1bc6ea32a946f1ba8
noncomputable def c475tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3481413426088) c475tlll c475tllr
noncomputable def c475tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15578df3255255e37cc9015548df3255255237cc9565548df3255950014cc9549548d33240028006ca9000148de2540005e37895549400533255955234cc9
noncomputable def c475tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x549578de3955955e378e5549548de39559552378e5015578de39552552348e5565548d239559500148e5000a005239552500148e5015548d239405552378e5
noncomputable def c475tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1483204689097) c475tlrl c475tlrr
noncomputable def c475tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98710145) c475tll c475tlr
noncomputable def c475trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5494005251959500149462ab31a468c8aad029163a2ab51a458e805c8000a1a015548bb498002c5c950e01540000c08002800050e000b1bc5438aac8291a32
noncomputable def c475trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcab2000294a4a90291a5292a4000294b2a90000a5292b200029480555e37946549578de5195255237946565548d25180555237946565548de5195955e37946
noncomputable def c475trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453127321926) c475trll c475trlr
noncomputable def c475trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x92b20a4557b2ac829155e92a40a4557b2a9029155e2ab20a4557a4acc691a52cab31a4694a4a94691a5292b20a4694b2ac8291a52caa51a46948aa9029155e
noncomputable def c475trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcab31bc5578000522e483caa51bc5578aacc6f155e92b31bc557b2acc69155e2aa51bc5578aacc69155e92a51a4557b2a9469155e92b31a4557a4a946f155e
noncomputable def c475trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732634355038) c475trrl c475trrr
noncomputable def c475tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3481342122578) c475trl c475trr
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22903180521) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f1bd237a4680052378c691052348ba2e48000), (unpackWindows 11 3 5 0x195664ac9559caa52548aa92b2a549402a80028000), c475t⟩
theorem c475tlll_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tlll.values = true := by
  decide +kernel
theorem c475tllr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tllr.values = true := by
  decide +kernel
theorem c475tll_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3481413426088) c475tlll c475tllr (by decide +kernel) c475tlll_closed c475tllr_closed
theorem c475tlrl_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tlrl.values = true := by
  decide +kernel
theorem c475tlrr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tlrr.values = true := by
  decide +kernel
theorem c475tlr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1483204689097) c475tlrl c475tlrr (by decide +kernel) c475tlrl_closed c475tlrr_closed
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98710145) c475tll c475tlr (by decide +kernel) c475tll_closed c475tlr_closed
theorem c475trll_closed : every (GhostNGram.checkLocal c475M c475S 2) c475trll.values = true := by
  decide +kernel
theorem c475trlr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475trlr.values = true := by
  decide +kernel
theorem c475trl_closed : every (GhostNGram.checkLocal c475M c475S 2) c475trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453127321926) c475trll c475trlr (by decide +kernel) c475trll_closed c475trlr_closed
theorem c475trrl_closed : every (GhostNGram.checkLocal c475M c475S 2) c475trrl.values = true := by
  decide +kernel
theorem c475trrr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475trrr.values = true := by
  decide +kernel
theorem c475trr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732634355038) c475trrl c475trrr (by decide +kernel) c475trrl_closed c475trrr_closed
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3481342122578) c475trl c475trr (by decide +kernel) c475trl_closed c475trr_closed
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 2) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22903180521) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 1098853397
noncomputable def c476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccc0e3c3b0c2cc0bf02f30b00230f4f3d3cc40300330c3103c7c02
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c476t⟩
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  decide +kernel
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 1162853397
noncomputable def c477tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2a64faa82aa0993eaa20ab824faa8baa0093eaa0aab824faa8baae093eaa0002824faa82aa0093eaa00003eaf18000000000600000264f1800000093d8520a8024faa8
noncomputable def c477tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32810001278ca060abbeafaa8baa0fabeaa0aabbeafaa8baaefabeaa0002beafaa82aa0fabeaa20aba64faa8baa0993eaa0aaba64faa8baae993eaa20a83eafaa8
noncomputable def c477tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244160584360) c477tlll c477tllr
noncomputable def c477tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5549f5bc1541527d6f055053132bc155d4004af040553132bc155d4c4caf040028006ba90154004af0400049f57950000c498a040003132795000157d5e555050012bc1
noncomputable def c477tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15527d5f7550549f57dd0154c4c9f7550531327dd55d4c4c9f7405500127dd54140049f7557555f5bc1015557d6f0550555f5bc1000a0049f7557500127dd
noncomputable def c477tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474593512385) c477tlrl c477tlrr
noncomputable def c477tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90059393) c477tll c477tlr
noncomputable def c477trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55001283e5414004a0f805b800091a000a993d438002beaf50e000af6264680003d89302000a000143957555f57dd015557d5f7550555f57dd01540000c08002824f50e
noncomputable def c477trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ea8000094a2aae0002528aa8000094a541557d60f957555f583e82a0000252950549f583e55d527d60f9575313283e0154c4ca0f9505313283e015527d60f805555f583e
noncomputable def c477trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474516035646) c477trll c477trlr
noncomputable def c477trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20ab824f556baae093d55aea8024f5562aa0093d55a0a8024f5562aae093d558aabbd8994a82aef62652a0a83d8994abaae0002528aa83d8994abaa0f62652aeabbd8994a
noncomputable def c477trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbaaefabd55800049ec483baa0fabd558aabbeaf55682aefabd55aeaba64f5562aa0fabd558aaba64f55682a0993d55aea8264f55682ae993d55a0a83eaf556
noncomputable def c477trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732332094806) c477trrl c477trrr
noncomputable def c477tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245059938634) c477trl c477trr
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474593511389) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2afac9f562640049f57a64f049f27b1ec48000), (unpackWindows 11 3 5 0x1755e0ab9557baa10540aa82aea541402a80028000), c477t⟩
theorem c477tlll_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tlll.values = true := by
  decide +kernel
theorem c477tllr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tllr.values = true := by
  decide +kernel
theorem c477tll_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244160584360) c477tlll c477tllr (by decide +kernel) c477tlll_closed c477tllr_closed
theorem c477tlrl_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tlrl.values = true := by
  decide +kernel
theorem c477tlrr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tlrr.values = true := by
  decide +kernel
theorem c477tlr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474593512385) c477tlrl c477tlrr (by decide +kernel) c477tlrl_closed c477tlrr_closed
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90059393) c477tll c477tlr (by decide +kernel) c477tll_closed c477tlr_closed
theorem c477trll_closed : every (GhostNGram.checkLocal c477M c477S 2) c477trll.values = true := by
  decide +kernel
theorem c477trlr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477trlr.values = true := by
  decide +kernel
theorem c477trl_closed : every (GhostNGram.checkLocal c477M c477S 2) c477trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474516035646) c477trll c477trlr (by decide +kernel) c477trll_closed c477trlr_closed
theorem c477trrl_closed : every (GhostNGram.checkLocal c477M c477S 2) c477trrl.values = true := by
  decide +kernel
theorem c477trrr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477trrr.values = true := by
  decide +kernel
theorem c477trr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732332094806) c477trrl c477trrr (by decide +kernel) c477trrl_closed c477trrr_closed
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245059938634) c477trl c477trr (by decide +kernel) c477trl_closed c477trr_closed
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 2) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474593511389) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 1226853397
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc08f3dc00bc023cc40f100c00cc30c4c3d
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33c3833303cffc2c30bcc2cf08c0e
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 1290853497
noncomputable def c479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf130c7c3103c4cfc00c303003f3cfc
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc0e303fc0230f7c3dc008c0e
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c479t⟩
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tl.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 74853597
noncomputable def c480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c00bc0230380f100c00fc30c4c3d
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c480t⟩
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  decide +kernel
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 138853597
noncomputable def c481tllll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x9655200291ba82aa5200291ba89495200291ba82e55200291ba85655200291ba8000000522dda0000008de2dda000000a46f17940000000000180000000029179400000bc6f17945495200291ba8
noncomputable def c481tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x56552a46f1ba896552a46f1ba854952a46f1ba894952a46f1ba82e552a46f1ba85655900291ba89655900291ba85495900291ba89495900291ba82e55900291ba82aa5900291ba8
noncomputable def c481tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 794571643816) c481tllll c481tlllr
noncomputable def c481tllrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x2e552bc6f1ba856552bc6f1ba82aa59a46f1ba854952bc6f1ba894952bc6f1ba82e559a46f1ba856559a46f1ba8000b9a46f1ba854959a46f1ba894959a46f1ba896559a46f1ba8
noncomputable def c481tllrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xaaa46f1bc8000aabc6f1bc896559bc6f1ba82aa59bc6f1ba8000aa00291bc894959bc6f1ba82e559bc6f1ba82aa52bc6f1ba8000b9bc6f1ba854959bc6f1ba856559bc6f1ba8
noncomputable def c481tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2644680813517736) c481tllrl c481tllrr
noncomputable def c481tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 750221876206504) c481tlll c481tllr
noncomputable def c481tlrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xcaa4a00014cc954a4a00014cc900008a46f16bd00008bc6f16bd92a4a00014cc90000505237ca9000058de37ca900000a45bb28100000bc5bb2810000500006ca900008002916bd
noncomputable def c481tlrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xcab2a05237cc954b2a05237cc954a4a05237cc90172a05237cc992b2a05237cc90155200014cc992a4a05237cc992b2a00014cc9cab2a00014cc954b2a00014cc9caa4a05237cc9
noncomputable def c481tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25469156150473) c481tlrll c481tlrlr
noncomputable def c481tlrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x92a4a000148e5caa4a000148e554b2a8de37cc9015528de37cc900005000148e50172a8de37cc992b2a8de37cc992a4a8de37cc9caa4a8de37cc954a4a8de37cc9cab2a8de37cc9
noncomputable def c481tlrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x172a052378e592b2a052378e592a4a052378e5caa4a052378e554a4a052378e554b2a000148e501552000148e50172a000148e592b2a000148e5cab2a000148e500005052378e5
noncomputable def c481tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1489056571672805) c481tlrrl c481tlrrr
noncomputable def c481tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23442017713353) c481tlrl c481tlrr
noncomputable def c481tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 12929) c481tll c481tlr
noncomputable def c481trlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x15528de378e5000aa0000030292b2a8de378e5cab2a8de378e554b2a8de378e5caa4a8de378e554a4a8de378e5000058de378e554b2a052378e501552052378e592a4a8de378e50172a8de378e5
noncomputable def c481trllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xcab2a0001494654b2a0001494654a4a000149460172a0001494692b2a00014946000aabc6f193692a4a00014946000b900000a1a000aa00291936000aaa46f1936caa4a00014946
noncomputable def c481trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 21474837774) c481trlll c481trllr
noncomputable def c481trlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0xcaa4a8de3794654a4a8de3794654b2a05237946015520523794692a4a8de379460172a0523794692b2a0523794692a4a05237946caa4a0523794654a4a05237946cab2a05237946
noncomputable def c481trlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x2aa5200000a525495900000a522e55200000a525655200000a529655200000a52015528de379465495200000a5292b2a8de37946cab2a8de3794654b2a8de379469495200000a52
noncomputable def c481trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 25471536560454) c481trlrl c481trlrr
noncomputable def c481trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 23441931585862) c481trll c481trlr
noncomputable def c481trrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x2aa520029155e000b90029155e2e5520029155e565520029155e965520029155e2aa5900000a52549520029155e2e55900000a525655900000a529655900000a52949520029155e
noncomputable def c481trrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x96552a46f155e2aa52a46f155e94952a46f155e2e552a46f155e56552a46f155e965590029155e2aa590029155e949590029155e2e5590029155e565590029155e54952a46f155e
noncomputable def c481trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1488021487162718) c481trrll c481trrlr
noncomputable def c481trrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x56552bc6f155e96552bc6f155e54952bc6f155e94952bc6f155e2e552bc6f155e56559a46f155e96559a46f155e54959a46f155e94959a46f155e2e559a46f155e2aa59a46f155e
noncomputable def c481trrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x522f403000008de2f4032aa59bc6f155e000050522d56e000058de2d56e2e559bc6f155e56559bc6f155e000b9bc6f155e54959bc6f155e94959bc6f155e96559bc6f155e
noncomputable def c481trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 750222278858078) c481trrrl c481trrrr
noncomputable def c481trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 797327693150) c481trrl c481trrr
noncomputable def c481tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2613921391315538) c481trl c481trr
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3565896683714789) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 5 0x8de370523700014bc6f1a46f1002918de2d0522d00000), (unpackWindows 24 4 5 0x2aa5996559565592e5599495954959000b92aa5296552565522e55294952549520155254b2acab2a92b2a0172a54a4acaa4a92a4a000aa0000500000), c481t⟩
theorem c481tllll_closed : every (GhostNGram.checkLocal c481M c481S 3) c481tllll.values = true := by
  decide +kernel
theorem c481tlllr_closed : every (GhostNGram.checkLocal c481M c481S 3) c481tlllr.values = true := by
  decide +kernel
theorem c481tlll_closed : every (GhostNGram.checkLocal c481M c481S 3) c481tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 794571643816) c481tllll c481tlllr (by decide +kernel) c481tllll_closed c481tlllr_closed
theorem c481tllrl_closed : every (GhostNGram.checkLocal c481M c481S 3) c481tllrl.values = true := by
  decide +kernel
theorem c481tllrr_closed : every (GhostNGram.checkLocal c481M c481S 3) c481tllrr.values = true := by
  decide +kernel
theorem c481tllr_closed : every (GhostNGram.checkLocal c481M c481S 3) c481tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2644680813517736) c481tllrl c481tllrr (by decide +kernel) c481tllrl_closed c481tllrr_closed
theorem c481tll_closed : every (GhostNGram.checkLocal c481M c481S 3) c481tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 750221876206504) c481tlll c481tllr (by decide +kernel) c481tlll_closed c481tllr_closed
theorem c481tlrll_closed : every (GhostNGram.checkLocal c481M c481S 3) c481tlrll.values = true := by
  decide +kernel
theorem c481tlrlr_closed : every (GhostNGram.checkLocal c481M c481S 3) c481tlrlr.values = true := by
  decide +kernel
theorem c481tlrl_closed : every (GhostNGram.checkLocal c481M c481S 3) c481tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25469156150473) c481tlrll c481tlrlr (by decide +kernel) c481tlrll_closed c481tlrlr_closed
theorem c481tlrrl_closed : every (GhostNGram.checkLocal c481M c481S 3) c481tlrrl.values = true := by
  decide +kernel
theorem c481tlrrr_closed : every (GhostNGram.checkLocal c481M c481S 3) c481tlrrr.values = true := by
  decide +kernel
theorem c481tlrr_closed : every (GhostNGram.checkLocal c481M c481S 3) c481tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1489056571672805) c481tlrrl c481tlrrr (by decide +kernel) c481tlrrl_closed c481tlrrr_closed
theorem c481tlr_closed : every (GhostNGram.checkLocal c481M c481S 3) c481tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23442017713353) c481tlrl c481tlrr (by decide +kernel) c481tlrl_closed c481tlrr_closed
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 3) c481tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 12929) c481tll c481tlr (by decide +kernel) c481tll_closed c481tlr_closed
theorem c481trlll_closed : every (GhostNGram.checkLocal c481M c481S 3) c481trlll.values = true := by
  decide +kernel
theorem c481trllr_closed : every (GhostNGram.checkLocal c481M c481S 3) c481trllr.values = true := by
  decide +kernel
theorem c481trll_closed : every (GhostNGram.checkLocal c481M c481S 3) c481trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 21474837774) c481trlll c481trllr (by decide +kernel) c481trlll_closed c481trllr_closed
theorem c481trlrl_closed : every (GhostNGram.checkLocal c481M c481S 3) c481trlrl.values = true := by
  decide +kernel
theorem c481trlrr_closed : every (GhostNGram.checkLocal c481M c481S 3) c481trlrr.values = true := by
  decide +kernel
theorem c481trlr_closed : every (GhostNGram.checkLocal c481M c481S 3) c481trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 25471536560454) c481trlrl c481trlrr (by decide +kernel) c481trlrl_closed c481trlrr_closed
theorem c481trl_closed : every (GhostNGram.checkLocal c481M c481S 3) c481trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 23441931585862) c481trll c481trlr (by decide +kernel) c481trll_closed c481trlr_closed
theorem c481trrll_closed : every (GhostNGram.checkLocal c481M c481S 3) c481trrll.values = true := by
  decide +kernel
theorem c481trrlr_closed : every (GhostNGram.checkLocal c481M c481S 3) c481trrlr.values = true := by
  decide +kernel
theorem c481trrl_closed : every (GhostNGram.checkLocal c481M c481S 3) c481trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1488021487162718) c481trrll c481trrlr (by decide +kernel) c481trrll_closed c481trrlr_closed
theorem c481trrrl_closed : every (GhostNGram.checkLocal c481M c481S 3) c481trrrl.values = true := by
  decide +kernel
theorem c481trrrr_closed : every (GhostNGram.checkLocal c481M c481S 3) c481trrrr.values = true := by
  decide +kernel
theorem c481trrr_closed : every (GhostNGram.checkLocal c481M c481S 3) c481trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 750222278858078) c481trrrl c481trrrr (by decide +kernel) c481trrrl_closed c481trrrr_closed
theorem c481trr_closed : every (GhostNGram.checkLocal c481M c481S 3) c481trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 797327693150) c481trrl c481trrr (by decide +kernel) c481trrl_closed c481trrr_closed
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 3) c481tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2613921391315538) c481trl c481trr (by decide +kernel) c481trl_closed c481trr_closed
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 3) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3565896683714789) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
