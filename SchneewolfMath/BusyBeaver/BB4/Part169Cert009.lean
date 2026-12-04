import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c482M : Machine 4 := unpackMachine4 202853597
noncomputable def c482tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x360a46ea0aac8291ba892b20a46ea32ac8291ba82aa40a46ea24a90291ba80000000060000046f118000000a45e532a90291ba8
noncomputable def c482tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5e23281cab31bc6ea00040291bb00000000ca04aacc6f1ba82aa51bc6ea24a946f1ba8caa51bc6ea24acc6f1ba8
noncomputable def c482tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745479080) c482tlll c482tllr
noncomputable def c482tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15578df3240555237cc9549548df3255955237cc9565400533241b50014cc9000148df6840028006ca9549400533240860014cc9
noncomputable def c482tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x159552378e50218005239405552378e5549548de39559500148e5565578df32400280148e5549400523941b500148e5
noncomputable def c482tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453139918025) c482tlrl c482tlrr
noncomputable def c482tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98793621) c482tll c482tlr
noncomputable def c482trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5654005251805c8000a1a00100a458f9525001494601540000c08002800050e549578de3955955e378e5000148de3b4002c6f150e
noncomputable def c482trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32a90000a52549578de5195955e3794692a400029495955237946021800525180555237946549548de5180555e37946
noncomputable def c482trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 117306378566) c482trll c482trlr
noncomputable def c482trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaac829155e2aa40a4557a4a9029155ecaa40a4557b6ac8000a524324000294a4ac8000a52cab200029490cc8000a52
noncomputable def c482trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x522f4032ab31bc557a4acc6f155ecab31bc557a4a946f155ecab20a4557800d829155e2aa51bc557b2a946f155e
noncomputable def c482trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2520208971102) c482trrl c482trrr
noncomputable def c482tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3756217338450) c482trl c482trr
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22915807461) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f1bd23700291bc41488000), (unpackWindows 15 3 5 0x6f2acc9592ab3954a4a9155202180da95952a4a015400200028000), c482t⟩
theorem c482tlll_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tlll.values = true := by
  decide +kernel
theorem c482tllr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tllr.values = true := by
  decide +kernel
theorem c482tll_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745479080) c482tlll c482tllr (by decide +kernel) c482tlll_closed c482tllr_closed
theorem c482tlrl_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tlrl.values = true := by
  decide +kernel
theorem c482tlrr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tlrr.values = true := by
  decide +kernel
theorem c482tlr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453139918025) c482tlrl c482tlrr (by decide +kernel) c482tlrl_closed c482tlrr_closed
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98793621) c482tll c482tlr (by decide +kernel) c482tll_closed c482tlr_closed
theorem c482trll_closed : every (GhostNGram.checkLocal c482M c482S 2) c482trll.values = true := by
  decide +kernel
theorem c482trlr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482trlr.values = true := by
  decide +kernel
theorem c482trl_closed : every (GhostNGram.checkLocal c482M c482S 2) c482trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 117306378566) c482trll c482trlr (by decide +kernel) c482trll_closed c482trlr_closed
theorem c482trrl_closed : every (GhostNGram.checkLocal c482M c482S 2) c482trrl.values = true := by
  decide +kernel
theorem c482trrr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482trrr.values = true := by
  decide +kernel
theorem c482trr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2520208971102) c482trrl c482trrr (by decide +kernel) c482trrl_closed c482trrr_closed
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3756217338450) c482trl c482trr (by decide +kernel) c482trl_closed c482trr_closed
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 2) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22915807461) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 394853597
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300203c4c3d3cf4c3100c033003f0f31
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff08c0e3c3bcc2cc0bf02c30b3c2
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 458853597
noncomputable def c484tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xad93eaa0aa8364faa82aae093eaa20ab824faa8baae093eaa0aa8024faa882a0093eaa0000370f180000000006000003eaf1800000093da52ea8024faa8
noncomputable def c484tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbaaefabeaa00000003281baa0fabeaa0aabbeafaa882aefabeaa0002beafaa82aa0fabeaa20abb64faa8baa0d93eaa0aabb64faa8baaed93eaa20a83eafaa8
noncomputable def c484tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244177361576) c484tlll c484tllr
noncomputable def c484tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x55d4f6caf0405549f5bc155d4004af040553db2bc15414f6caf040003db8795000a001aea400049f57950001878ca040003da8281000157d5e555050012bc1
noncomputable def c484tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15753db27dd015527d5f7557500127dd0154f6c9f755053db27dd55d557d6f0400280127dd55d527d6f0405555f5bc1541557d6f0550500127dd
noncomputable def c484tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444528741313) c484tlrl c484tlrr
noncomputable def c484tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90059393) c484tll c484tlr
noncomputable def c484trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5414004a0f9575001283e000adc3d43805b800091a000b27b70880550000302000a000143950555f57dd55d527d5f7405555f57dd55d557d5f74002beaf50e
noncomputable def c484trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x82ae000252aeab800094a0154f6e20fa0a8000094abaa0000252805555f583e541557d60f950549f583e55d4f6ca0f805549f583e55d527d60f957555f583e
noncomputable def c484trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444515883070) c484trll c484trlr
noncomputable def c484trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2aa0d93d55a0a8364f5562aae093d55a0ab824f556baae093d558aa8024f55682a0093d55a0abc9ed94abaa127b6528aabc9ed94abaaf27b652aea8024f556
noncomputable def c484trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa849ed962000127b500caabbeaf55682aefabd55aeabbeaf5562aa0fabd55a0a83eaf5562aaed93d55a0abb64f556baaed93d55aea83eaf556
noncomputable def c484trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206250034518) c484trrl c484trrr
noncomputable def c484tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244197931338) c484trl c484trr
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444528740317) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf6e2afac9f57b640049b87beaf6c9e093e4f68000), (unpackWindows 11 3 5 0x1755e0ab9557baa10540aa82aea541402a80028000), c484t⟩
theorem c484tlll_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tlll.values = true := by
  decide +kernel
theorem c484tllr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tllr.values = true := by
  decide +kernel
theorem c484tll_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244177361576) c484tlll c484tllr (by decide +kernel) c484tlll_closed c484tllr_closed
theorem c484tlrl_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tlrl.values = true := by
  decide +kernel
theorem c484tlrr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tlrr.values = true := by
  decide +kernel
theorem c484tlr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444528741313) c484tlrl c484tlrr (by decide +kernel) c484tlrl_closed c484tlrr_closed
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90059393) c484tll c484tlr (by decide +kernel) c484tll_closed c484tlr_closed
theorem c484trll_closed : every (GhostNGram.checkLocal c484M c484S 2) c484trll.values = true := by
  decide +kernel
theorem c484trlr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484trlr.values = true := by
  decide +kernel
theorem c484trl_closed : every (GhostNGram.checkLocal c484M c484S 2) c484trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444515883070) c484trll c484trlr (by decide +kernel) c484trll_closed c484trlr_closed
theorem c484trrl_closed : every (GhostNGram.checkLocal c484M c484S 2) c484trrl.values = true := by
  decide +kernel
theorem c484trrr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484trrr.values = true := by
  decide +kernel
theorem c484trr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206250034518) c484trrl c484trrr (by decide +kernel) c484trrl_closed c484trrr_closed
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244197931338) c484trl c484trr (by decide +kernel) c484trl_closed c484trr_closed
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 2) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444528740317) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 522853597
noncomputable def c485tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2a24faa82aa0893eaa20ab824faa8baa0093eaa0aab824faa8baae093eaa0002824faa82aa0093eaa00003eaf18000000000600000224f1800000093da520a8024faa8
noncomputable def c485tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32810001278ca060abbeafaa8baa0fabeaa0aabbeafaa8baaefabeaa0002beafaa82aa0fabeaa20aba24faa8baa0893eaa0aaba24faa8baae893eaa20a83eafaa8
noncomputable def c485tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244156390056) c485tlll c485tllr
noncomputable def c485tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5549f5bc1541527d6f055053512bc155d4004af040553512bc155d4d44af040028006ba90154004af0400049f57950000d418a040003512795000157d5e555050012bc1
noncomputable def c485tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15527d5f7550549f57dd0154d449f7550535127dd55d4d449f7405500127dd54140049f7557555f5bc1015557d6f0550555f5bc1000a0049f7557500127dd
noncomputable def c485tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474593512385) c485tlrl c485tlrr
noncomputable def c485tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90059393) c485tll c485tlr
noncomputable def c485trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55001283e5414004a0f805b800091a000a893d438002beaf50e000af6a24680003da8302000a000143957555f57dd015557d5f7550555f57dd01540000c08002824f50e
noncomputable def c485trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ea8000094a2aae0002528aa8000094a541557d60f957555f583e82a0000252950549f583e55d527d60f9575351283e0154d44a0f9505351283e015527d60f805555f583e
noncomputable def c485trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474516035646) c485trll c485trlr
noncomputable def c485trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20ab824f556baae093d55aea8024f5562aa0093d55a0a8024f5562aae093d558aabbda894a82aef6a252a0a83da894abaae0002528aa83da894abaa0f6a252aeabbda894a
noncomputable def c485trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbaaefabd55800049ed403baa0fabd558aabbeaf55682aefabd55aeaba24f5562aa0fabd558aaba24f55682a0893d55aea8224f55682ae893d55a0a83eaf556
noncomputable def c485trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732327900502) c485trrl c485trrr
noncomputable def c485tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245059938634) c485trl c485trr
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474593511389) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2afac9f56a240049f57a24f049f27b5ed40000), (unpackWindows 11 3 5 0x1755e0ab9557baa10540aa82aea541402a80028000), c485t⟩
theorem c485tlll_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tlll.values = true := by
  decide +kernel
theorem c485tllr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tllr.values = true := by
  decide +kernel
theorem c485tll_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244156390056) c485tlll c485tllr (by decide +kernel) c485tlll_closed c485tllr_closed
theorem c485tlrl_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tlrl.values = true := by
  decide +kernel
theorem c485tlrr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tlrr.values = true := by
  decide +kernel
theorem c485tlr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474593512385) c485tlrl c485tlrr (by decide +kernel) c485tlrl_closed c485tlrr_closed
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90059393) c485tll c485tlr (by decide +kernel) c485tll_closed c485tlr_closed
theorem c485trll_closed : every (GhostNGram.checkLocal c485M c485S 2) c485trll.values = true := by
  decide +kernel
theorem c485trlr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485trlr.values = true := by
  decide +kernel
theorem c485trl_closed : every (GhostNGram.checkLocal c485M c485S 2) c485trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474516035646) c485trll c485trlr (by decide +kernel) c485trll_closed c485trlr_closed
theorem c485trrl_closed : every (GhostNGram.checkLocal c485M c485S 2) c485trrl.values = true := by
  decide +kernel
theorem c485trrr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485trrr.values = true := by
  decide +kernel
theorem c485trr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732327900502) c485trrl c485trrr (by decide +kernel) c485trrl_closed c485trrr_closed
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245059938634) c485trl c485trr (by decide +kernel) c485trl_closed c485trr_closed
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 2) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474593511389) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 586853597
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc08f3dc00bc023cc40f100c00fc30c4c3d
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33c380030c0ffc2c30bcc2cf08c0e
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 778853597
noncomputable def c487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30383f33ff7002f0080f130f43fc00c00fc30c4cfd
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c487t⟩
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  decide +kernel
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 842853597
noncomputable def c488tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24ac8291ba892a40a46ea32a90291ba82ab20a46ea000002917940000000060000046f118000011bec600aa90291ba8
noncomputable def c488tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x328192b31bc6ea32acc6f1ba800120a46ec32a946f1ba8000b1bc6ea0aa946f1ba892a51bc6ea0aacc6f1ba8
noncomputable def c488tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3482281647016) c488tlll c488tllr
noncomputable def c488tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15255237cc9565400533240960014cc9015548df3240028006ca900017d8ca040005e37895000148df6955250014cc9
noncomputable def c488tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x152552378e55654005239409600148e5015548de39400280148e5015578df3255255e37cc9565578df32552500148e5
noncomputable def c488tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1483192106185) c488tlrl c488tlrr
noncomputable def c488tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98710145) c488tll c488tlr
noncomputable def c488trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4829163e000b1bc5438002c6fb50e017200028680550000302015578de3955255e378e5565578de394002800050e
noncomputable def c488trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24a90000a52015578de5195255e37946565578de5195255237946565400525180960014946015548de5195955237946
noncomputable def c488trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453041207622) c488trll c488trlr
noncomputable def c488trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24ac829155e92a40a4557b2a9029155e2ab20a455792cc8000a524b24000294a4ac8000a52cab20002948aa9029155e
noncomputable def c488trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x522f483cab31bc5578055523796e015578de5b8aacc6f155e2aa51bc557a4a946f155ecaa51bc557a4acc6f155e
noncomputable def c488trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3482281645406) c488trrl c488trrr
noncomputable def c488tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3481339431506) c488trl c488trr
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1483192105189) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x11beef1bd23700291bc41488000), (unpackWindows 13 3 5 0x655992b255672a949522aa404b15952a4a015400240028000), c488t⟩
theorem c488tlll_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tlll.values = true := by
  decide +kernel
theorem c488tllr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tllr.values = true := by
  decide +kernel
theorem c488tll_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3482281647016) c488tlll c488tllr (by decide +kernel) c488tlll_closed c488tllr_closed
theorem c488tlrl_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tlrl.values = true := by
  decide +kernel
theorem c488tlrr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tlrr.values = true := by
  decide +kernel
theorem c488tlr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1483192106185) c488tlrl c488tlrr (by decide +kernel) c488tlrl_closed c488tlrr_closed
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98710145) c488tll c488tlr (by decide +kernel) c488tll_closed c488tlr_closed
theorem c488trll_closed : every (GhostNGram.checkLocal c488M c488S 2) c488trll.values = true := by
  decide +kernel
theorem c488trlr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488trlr.values = true := by
  decide +kernel
theorem c488trl_closed : every (GhostNGram.checkLocal c488M c488S 2) c488trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453041207622) c488trll c488trlr (by decide +kernel) c488trll_closed c488trlr_closed
theorem c488trrl_closed : every (GhostNGram.checkLocal c488M c488S 2) c488trrl.values = true := by
  decide +kernel
theorem c488trrr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488trrr.values = true := by
  decide +kernel
theorem c488trr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3482281645406) c488trrl c488trrr (by decide +kernel) c488trrl_closed c488trrr_closed
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3481339431506) c488trl c488trr (by decide +kernel) c488trl_closed c488trr_closed
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 2) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1483192105189) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 1034853597
noncomputable def c489tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24ac8291ba892a40a46ea32a90291ba82ab20a46ea000002917940000000060000045e918000011bc4600aa90291ba8
noncomputable def c489tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x328192b31bc6ea32acc6f1ba82ab40a46ec32a946f1ba8000b1bc6ea0aa946f1ba892a51bc6ea0aacc6f1ba8
noncomputable def c489tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3482281647016) c489tlll c489tllr
noncomputable def c489tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15955237cc9569800533240555237cc9549548df3255250014cc90001788ca040005e37895000a001b2a55950014cc9
noncomputable def c489tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x159552378e55698005239405552378e5549548de39552500148e5549578df3255955e37cc9000a005239559500148e5
noncomputable def c489tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22915808457) c489tlrl c489tlrr
noncomputable def c489tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 64107137) c489tll c489tlr
noncomputable def c489trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55522fd26000b17a5438002c6f150e017200028680550000302549578de3955955e378e5015548df3a4002800050e
noncomputable def c489trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15955e37946565548de5180555e37946549578de5180555237946549400525195950014946569800525195255237946
noncomputable def c489trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733636793918) c489trll c489trlr
noncomputable def c489trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaac829155e2aa40a4557a4a9029155ecaa40a4557b2ac8000a52caa4000294b4c90000a5292b2000294b4cc8000a52
noncomputable def c489trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x148bd20e4acc6f155ecab31bc557b2a946f155ecab20a45578aa946f155e92a51bc5578aacc6f155e
noncomputable def c489trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2520208971102) c489trrl c489trrr
noncomputable def c489tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2519266757202) c489trl c489trr
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22915807461) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbc6f48dc00a46f1052348be2f48000), (unpackWindows 13 3 5 0x155acab32564aace55292a455495a62b2a549402a80028000), c489t⟩
theorem c489tlll_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tlll.values = true := by
  decide +kernel
theorem c489tllr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tllr.values = true := by
  decide +kernel
theorem c489tll_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3482281647016) c489tlll c489tllr (by decide +kernel) c489tlll_closed c489tllr_closed
theorem c489tlrl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tlrl.values = true := by
  decide +kernel
theorem c489tlrr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tlrr.values = true := by
  decide +kernel
theorem c489tlr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22915808457) c489tlrl c489tlrr (by decide +kernel) c489tlrl_closed c489tlrr_closed
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 64107137) c489tll c489tlr (by decide +kernel) c489tll_closed c489tlr_closed
theorem c489trll_closed : every (GhostNGram.checkLocal c489M c489S 2) c489trll.values = true := by
  decide +kernel
theorem c489trlr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489trlr.values = true := by
  decide +kernel
theorem c489trl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733636793918) c489trll c489trlr (by decide +kernel) c489trll_closed c489trlr_closed
theorem c489trrl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489trrl.values = true := by
  decide +kernel
theorem c489trrr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489trrr.values = true := by
  decide +kernel
theorem c489trr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2520208971102) c489trrl c489trrr (by decide +kernel) c489trrl_closed c489trrr_closed
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2519266757202) c489trl c489trr (by decide +kernel) c489trl_closed c489trr_closed
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 2) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22915807461) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 1098853597
noncomputable def c490tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32a946f1ba8d3251bc6ea34cc8291ba892b20a46ea32ac8291ba892a51bc6ea32a90291ba8d3240a46ea000046f179400000000600000029179492a40a46ea005c8291ba8
noncomputable def c490tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x15950014cc9665400533259250014cc9000a001b2a55250014cc92e54005332405d46f1bb00000000ca074ccc6f1ba892b31bc6ea32acc6f1ba801740a46ec000045e9281
noncomputable def c490tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24904670120) c490tlll c490tllr
noncomputable def c490tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xba65e37cc9000a00523955955e37cc9649578df324b955e37cc9665578df3259955237cc92e9948df324b955237cc9549548df3259255237cc9565548df3255255e37cc9
noncomputable def c490tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xba652378e5000b78de39559552378e5649548de394b9552378e5665548de394ba600148e5000b48de39559500148e564940052394b9500148e56654005239552552378e5
noncomputable def c490tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453041207525) c490tlrl c490tlrr
noncomputable def c490tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 800474614985) c490tll c490tlr
noncomputable def c490trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2de2fd2601740a458f805c8000a1a01540000c08002800050e000b48bf498ba65e378e5000b48df3a55955e378e5649578de394b955e378e5665578de394002de37ce9
noncomputable def c490trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xba65237946549578de5195955237946649548de518b955237946665548de51999500149462e980052518b950014946549400525199250014946565400525195255237946
noncomputable def c490trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25038886462) c490trll c490trlr
noncomputable def c490trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32a9029155ed3240a4557b4cc8000a5292b2000294b2ac8000a5292a40a4557a4a90000a52caa400029499955e379462e5578de5195955e379462e9978de51b4c90000a52
noncomputable def c490trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x148bd20c0005e2f48392b31bc557b2acc6f155ed3331bc557b2a946f155ed3251bc557b4cc829155e92b20a4557b2ac829155e92a51bc557805cc6f155e
noncomputable def c490trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24832972126) c490trrl c490trrr
noncomputable def c490tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1728017824070) c490trl c490trr
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453139917029) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbc6f48dc00a46f1052378be9178000), (unpackWindows 16 3 5 0x175a6672acc9590173a64b2a949522e98cca9595172a6494a9280028000), c490t⟩
theorem c490tlll_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tlll.values = true := by
  decide +kernel
theorem c490tllr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tllr.values = true := by
  decide +kernel
theorem c490tll_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24904670120) c490tlll c490tllr (by decide +kernel) c490tlll_closed c490tllr_closed
theorem c490tlrl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tlrl.values = true := by
  decide +kernel
theorem c490tlrr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tlrr.values = true := by
  decide +kernel
theorem c490tlr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453041207525) c490tlrl c490tlrr (by decide +kernel) c490tlrl_closed c490tlrr_closed
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 800474614985) c490tll c490tlr (by decide +kernel) c490tll_closed c490tlr_closed
theorem c490trll_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trll.values = true := by
  decide +kernel
theorem c490trlr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trlr.values = true := by
  decide +kernel
theorem c490trl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25038886462) c490trll c490trlr (by decide +kernel) c490trll_closed c490trlr_closed
theorem c490trrl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trrl.values = true := by
  decide +kernel
theorem c490trrr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trrr.values = true := by
  decide +kernel
theorem c490trr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24832972126) c490trrl c490trrr (by decide +kernel) c490trrl_closed c490trrr_closed
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1728017824070) c490trl c490trr (by decide +kernel) c490trl_closed c490trr_closed
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 2) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453139917029) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 1162853597
noncomputable def c491tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2a64faa82aa0993eaa20ab824faa8baa0093eaa0aab824faa8baae093eaa0002824faa82aa0093eaa00003eaf18000000000600000264f1800000093da520a8024faa8
noncomputable def c491tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32810001278ca060abbeafaa8baa0fabeaa0aabbeafaa8baaefabeaa0002beafaa82aa0fabeaa20aba64faa8baa0993eaa0aaba64faa8baae993eaa20a83eafaa8
noncomputable def c491tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244160584360) c491tlll c491tllr
noncomputable def c491tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5549f5bc1541527d6f055053532bc155d4004af040553532bc155d4d4caf040028006ba90154004af0400049f57950000d498a040003532795000157d5e555050012bc1
noncomputable def c491tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15527d5f7550549f57dd0154d4c9f7550535327dd55d4d4c9f7405500127dd54140049f7557555f5bc1015557d6f0550555f5bc1000a0049f7557500127dd
noncomputable def c491tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474593512385) c491tlrl c491tlrr
noncomputable def c491tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90059393) c491tll c491tlr
noncomputable def c491trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55001283e5414004a0f805b800091a000a993d438002beaf50e000af6a64680003da9302000a000143957555f57dd015557d5f7550555f57dd01540000c08002824f50e
noncomputable def c491trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ea8000094a2aae0002528aa8000094a541557d60f957555f583e82a0000252950549f583e55d527d60f9575353283e0154d4ca0f9505353283e015527d60f805555f583e
noncomputable def c491trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474516035646) c491trll c491trlr
noncomputable def c491trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20ab824f556baae093d55aea8024f5562aa0093d55a0a8024f5562aae093d558aabbda994a82aef6a652a0a83da994abaae0002528aa83da994abaa0f6a652aeabbda994a
noncomputable def c491trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbaaefabd55800049ed483baa0fabd558aabbeaf55682aefabd55aeaba64f5562aa0fabd558aaba64f55682a0993d55aea8264f55682ae993d55a0a83eaf556
noncomputable def c491trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732332094806) c491trrl c491trrr
noncomputable def c491tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245059938634) c491trl c491trr
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474593511389) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2afac9f56a640049f57a64f049f27b5ed48000), (unpackWindows 11 3 5 0x1755e0ab9557baa10540aa82aea541402a80028000), c491t⟩
theorem c491tlll_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tlll.values = true := by
  decide +kernel
theorem c491tllr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tllr.values = true := by
  decide +kernel
theorem c491tll_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244160584360) c491tlll c491tllr (by decide +kernel) c491tlll_closed c491tllr_closed
theorem c491tlrl_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tlrl.values = true := by
  decide +kernel
theorem c491tlrr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tlrr.values = true := by
  decide +kernel
theorem c491tlr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474593512385) c491tlrl c491tlrr (by decide +kernel) c491tlrl_closed c491tlrr_closed
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90059393) c491tll c491tlr (by decide +kernel) c491tll_closed c491tlr_closed
theorem c491trll_closed : every (GhostNGram.checkLocal c491M c491S 2) c491trll.values = true := by
  decide +kernel
theorem c491trlr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491trlr.values = true := by
  decide +kernel
theorem c491trl_closed : every (GhostNGram.checkLocal c491M c491S 2) c491trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474516035646) c491trll c491trlr (by decide +kernel) c491trll_closed c491trlr_closed
theorem c491trrl_closed : every (GhostNGram.checkLocal c491M c491S 2) c491trrl.values = true := by
  decide +kernel
theorem c491trrr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491trrr.values = true := by
  decide +kernel
theorem c491trr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732332094806) c491trrl c491trrr (by decide +kernel) c491trrl_closed c491trrr_closed
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245059938634) c491trl c491trr (by decide +kernel) c491trl_closed c491trr_closed
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 2) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474593511389) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 1226853597
noncomputable def c492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c00bc0230380f100c00fc30c4c3d
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c492t⟩
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  decide +kernel
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 1290877237
noncomputable def c493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc00bc0230380f100c000c30c4c3d
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c493t⟩
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  decide +kernel
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 1290877337
noncomputable def c494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc00bc0230380f100c000c30c4c3d
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c494t⟩
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  decide +kernel
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 1290877457
noncomputable def c495t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc00bc0230380f100c003c30c4c3d
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c495t⟩
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  decide +kernel
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 1290877557
noncomputable def c496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc00bc0230380f100c003c30c4c3d
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c496t⟩
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  decide +kernel
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 2954877217
noncomputable def c497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d00f4c3d0cf4f3100c033030c40f1
noncomputable def c497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3038f0e030f0c2f00b302fc0bcc2
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c497t⟩
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tl.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tr.values = true := by
  decide +kernel
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 3594877217
noncomputable def c498tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x700148b50000dddda540028006ca90000d48ca055ccddbbba80000000ca0400047e3281000b76eeea15c951bbba8573346eeea0000523f180000000006000005da9180000b46eeea15c95dbbba8
noncomputable def c498tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1540000c08002800050e92b8ddddb972ae00146e52ab8ddddb972ae37776e52ab80051b972ae3777cc9000a0051b94aae3777cc992b800533272ae0014cc992b8dddf3264ae00146e5
noncomputable def c498tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733902621897) c498tll c498tlr
noncomputable def c498trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x573346ed5795c95dbb55e57320002948aae0014946572400029495c951bb55e92b8ddde4db2ae00149362ab8ddde4d80556eede26000b48fd43805c8000a1a92b800524db2ae3777936
noncomputable def c498trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe495bbb77cf9956eeddf3e6540a377cc055028ddf3e4940a377cc0556eeddf300000a35c5c0550291e7e0001bbb520f9256eede6ee4940a379bb995028de6ee655bbb79b80000291fbb
noncomputable def c498tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1498102347102) c498trl c498trr
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 769299726) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x291fddbba376dddc00a0291ddda0a36ed48000), (unpackWindows 10 3 5 0x32ae495c2ab8ae655c9732ae49402a80028000), c498t⟩
theorem c498tll_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tll.values = true := by
  decide +kernel
theorem c498tlr_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tlr.values = true := by
  decide +kernel
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733902621897) c498tll c498tlr (by decide +kernel) c498tll_closed c498tlr_closed
theorem c498trl_closed : every (GhostNGram.checkLocal c498M c498S 2) c498trl.values = true := by
  decide +kernel
theorem c498trr_closed : every (GhostNGram.checkLocal c498M c498S 2) c498trr.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 2) c498tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1498102347102) c498trl c498trr (by decide +kernel) c498trl_closed c498trr_closed
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 2) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 769299726) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 4234877217
noncomputable def c499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc008c023cf4c3d0cf400203c43313cc403100c033030c403d
noncomputable def c499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30c0cf0c3800e3038f0e33080c2c308f020c0b302fc0bcc2
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c499t⟩
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tl.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tr.values = true := by
  decide +kernel
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 4874877217
noncomputable def c500tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2ab4004af040028006ba9001c004af0400037a32810000000ca0400035232810000dcd5a555a855b9aa856af26e6aa0002d5b9aa8000b26e6aa00000000180000156a460000049bd18056a126e6aa15abd5b9aa8
noncomputable def c500tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2d5a950e01540000c08002800050e82b4dcd5b76ead00126dd2ab4dcd5b76ead37356dd2ab40049b7400280126dd001c0049b760ad3735bc1bab4004af04aad3735bc1bab4dcd6f060ad00126dd
noncomputable def c500tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245462666177) c500tll c500tlr
noncomputable def c500trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x15abc9b955656ae00025295a849b955656a0000252aead373583603a000025280eb800094a2ab4dcd60da0ad0012836bab4004a0d80070012836016e000246805566add262ab4004a0da0ad3735836
noncomputable def c500trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x357566adceb01559ab73af50566adcebd41409373ac000024debb015409373af575024dceb00019ab520f57566add66015409375db575024dd6656af56e555b505024dd66d4159ab7598000024d717
noncomputable def c500tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1488296056150) c500trl c500trr
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 748410126) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x49bdab7326e5b9a8012cd5a0936ad48000), (unpackWindows 11 3 5 0x1756a0ad155a56aead400076aead41402a80028000), c500t⟩
theorem c500tll_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tll.values = true := by
  decide +kernel
theorem c500tlr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tlr.values = true := by
  decide +kernel
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245462666177) c500tll c500tlr (by decide +kernel) c500tll_closed c500tlr_closed
theorem c500trl_closed : every (GhostNGram.checkLocal c500M c500S 2) c500trl.values = true := by
  decide +kernel
theorem c500trr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500trr.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1488296056150) c500trl c500trr (by decide +kernel) c500trl_closed c500trr_closed
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 2) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 748410126) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 5194877217
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc0e000c00f30f700200c0c3103c7c02
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 5514877217
noncomputable def c502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc0e000c00f30f700200c0c3103c7c02
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c502t⟩
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  decide +kernel
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 7690877217
noncomputable def c503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33cc0e3c3b0c2cc0bf02f30b00230f4f3d3cc40300cc0c3103c7c02
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c503t⟩
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  decide +kernel
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 9354877217
noncomputable def c504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc008c3d0cf4f3d0cc4f3100c033030c40f1
noncomputable def c504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf3038f0e030ccc2cc0bf02c30bcc2
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c504t⟩
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tl.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tr.values = true := by
  decide +kernel
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
