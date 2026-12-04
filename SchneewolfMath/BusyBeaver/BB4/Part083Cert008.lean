import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part083
noncomputable def c1068M : Machine 4 := unpackMachine4 12227183227
noncomputable def c1068tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4c6c002a4d131b35ea9348da400014a236929af5288da4d7e94a009b6b9991400120116c7009b0002914000000004013690000508026cfe66450004f325b1c
noncomputable def c1068tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x22810000fe64a04004b5fae68b4a8a6bd5c2d2a35fa5704da4d7f29913693f5ca6402620536cf0098bd4db3c0263a536cf0004a9afe68
noncomputable def c1068tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1312984181044) c1068tll c1068tlr
noncomputable def c1068trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x26cf535f2809b694d7ca4da4fd29b4400000453820001cc94e0931b35ea6c94c6cfd29b2409b000a6c90000d7f32940003f5cca54c6c0029b2536935ea6d1
noncomputable def c1068trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4a9afd470012a6be36c0003f5a4830000a6bf49c00035fad270000229d20c00064a748302620535f68098bd4d7da0263a535f6800035fa483
noncomputable def c1068tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1209325530) c1068trl c1068trr
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 112824961) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x7eb8d7f1afd6b997f32a6bf4a6bd4d029afd29af5000ae64a01140010000), (unpackWindows 6 3 5 0x131b01364da404c40048000), c1068t⟩
theorem c1068tll_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tll.values = true := by
  decide +kernel
theorem c1068tlr_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tlr.values = true := by
  decide +kernel
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1312984181044) c1068tll c1068tlr (by decide +kernel) c1068tll_closed c1068tlr_closed
theorem c1068trl_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068trl.values = true := by
  decide +kernel
theorem c1068trr_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068trr.values = true := by
  decide +kernel
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1209325530) c1068trl c1068trr (by decide +kernel) c1068trl_closed c1068trr_closed
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 2) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 112824961) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 12227191227
noncomputable def c1069tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3133c3030cc0f33033c0000030000c0f00c00c
noncomputable def c1069tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf0f3c80f3300fcc30f233cc40f3d003c80cf2
noncomputable def c1069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1069tl c1069tr
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1069t⟩
theorem c1069tl_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tl.values = true := by
  decide +kernel
theorem c1069tr_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069tr.values = true := by
  decide +kernel
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 2) c1069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1069tl c1069tr (by decide +kernel) c1069tl_closed c1069tr_closed
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 14787047227
noncomputable def c1070tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2c0c40f2c3cbccc000300c3330031
noncomputable def c1070tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffff30fcf3f33fcc3ff
noncomputable def c1070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1070tl c1070tr
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1070t⟩
theorem c1070tl_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070tl.values = true := by
  decide +kernel
theorem c1070tr_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070tr.values = true := by
  decide +kernel
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1070tl c1070tr (by decide +kernel) c1070tl_closed c1070tr_closed
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 16067055227
noncomputable def c1071tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c8ccdf3340f2f330031000300c3333031
noncomputable def c1071tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffcff3f3c83f3cfcfff3
noncomputable def c1071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1071tl c1071tr
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1071t⟩
theorem c1071tl_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tl.values = true := by
  decide +kernel
theorem c1071tr_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071tr.values = true := by
  decide +kernel
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1071tl c1071tr (by decide +kernel) c1071tl_closed c1071tr_closed
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 16067063227
noncomputable def c1072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb00d3337ccdf330031000300c3333031
noncomputable def c1072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffcfccff333cbcf20fcfff3
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1072t⟩
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tl.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tr.values = true := by
  decide +kernel
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 16067095227
noncomputable def c1073tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cc0f330c00c00c30c30cc03000cc0000030000003030cc0
noncomputable def c1073tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f300ffc30f2033c83cf20c3343ccd300c4033130cc400f2
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1073t⟩
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tl.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073tr.values = true := by
  decide +kernel
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 2) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 16067103227
noncomputable def c1074tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc4cc0c0c3330300000030000c3000c00c
noncomputable def c1074tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc30f200fcc30cd030c4cc3100c3400f2
noncomputable def c1074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1074tl c1074tr
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1074t⟩
theorem c1074tl_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074tl.values = true := by
  decide +kernel
theorem c1074tr_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074tr.values = true := by
  decide +kernel
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1074tl c1074tr (by decide +kernel) c1074tl_closed c1074tr_closed
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 16067175227
noncomputable def c1075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x31c0c4fcc0f333ccff330cc333300c000000c0333ccc
noncomputable def c1075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff3fcfff3cfffcf20fcf0f2f3f40f233cb3f3
noncomputable def c1075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1075tl c1075tr
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1075t⟩
theorem c1075tl_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tl.values = true := by
  decide +kernel
theorem c1075tr_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tr.values = true := by
  decide +kernel
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1075tl c1075tr (by decide +kernel) c1075tl_closed c1075tr_closed
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 16067183227
noncomputable def c1076tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x254a000a93400139e96c7294900005288da400014a009b373d914000000004013690000508026c000a4500048045b1c
noncomputable def c1076tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x292a67ada64b4a39eb6cf292a014da64b4a80536992d28814db3c9528dcf64d251b373d934a4a20536cf2928e7adb3c
noncomputable def c1076tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2549868439860) c1076tlll c1076tllr
noncomputable def c1076tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd814dcbd8da5d6e69d000000022810000dcf4a0694975b9a74a524a6e69d136929b9a748da4a6e69d136975b9a74
noncomputable def c1076tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9528dcf5b2409b000a6c9946c0029b26d2de7adcbdb4b605372f400de7adcbda4b79eb72f654a000a6c9
noncomputable def c1076tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2829713726653) c1076tlrl c1076tlrr
noncomputable def c1076tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3103759456868) c1076tll c1076tlr
noncomputable def c1076trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x236975b9eed0001d6e7bb694975b9eed4da5d6e7bb536929b9eed946cdcf5b2400029b9eeda524a6e7bb636929b9eed
noncomputable def c1076trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb4a20535f68004814d7daa4a20535f6a92a67ad7d200019e94e0a92a014d7d2b4a80535f4ad2a67ad7d2
noncomputable def c1076trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c1076trll c1076trlr
noncomputable def c1076trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x236929afdc70001d6bf69e94929afdc74da4a6bf71c00074a7483a4a39eb5f6ad28e7ad7da0000229d20c00029afda7
noncomputable def c1076trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8da5d6be34e94975af8d34da5d6be34d36929af8d34da5d6bf71e36975afdc7a524a6be34e36929af8d3
noncomputable def c1076trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2837217738183) c1076trrl c1076trrr
noncomputable def c1076tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1316673498) c1076trl c1076trr
noncomputable def c1076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41665418953) c1076tl c1076tr
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1b9ef5b953739eb40a6800acf4a01140010000), (unpackWindows 12 3 5 0x946c04da54a5a54a4a91b493695292b4a349440048000), c1076t⟩
theorem c1076tlll_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tlll.values = true := by
  decide +kernel
theorem c1076tllr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tllr.values = true := by
  decide +kernel
theorem c1076tll_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2549868439860) c1076tlll c1076tllr (by decide +kernel) c1076tlll_closed c1076tllr_closed
theorem c1076tlrl_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tlrl.values = true := by
  decide +kernel
theorem c1076tlrr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tlrr.values = true := by
  decide +kernel
theorem c1076tlr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2829713726653) c1076tlrl c1076tlrr (by decide +kernel) c1076tlrl_closed c1076tlrr_closed
theorem c1076tl_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3103759456868) c1076tll c1076tlr (by decide +kernel) c1076tll_closed c1076tlr_closed
theorem c1076trll_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076trll.values = true := by
  decide +kernel
theorem c1076trlr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076trlr.values = true := by
  decide +kernel
theorem c1076trl_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c1076trll c1076trlr (by decide +kernel) c1076trll_closed c1076trlr_closed
theorem c1076trrl_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076trrl.values = true := by
  decide +kernel
theorem c1076trrr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076trrr.values = true := by
  decide +kernel
theorem c1076trr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2837217738183) c1076trrl c1076trrr (by decide +kernel) c1076trrl_closed c1076trrr_closed
theorem c1076tr_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1316673498) c1076trl c1076trr (by decide +kernel) c1076trl_closed c1076trr_closed
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 2) c1076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41665418953) c1076tl c1076tr (by decide +kernel) c1076tl_closed c1076tr_closed
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 16067199227
noncomputable def c1077tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c8cfdf3f40f2f330031000300c3333031
noncomputable def c1077tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffcff3f3c83f3cfcfff3
noncomputable def c1077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1077tl c1077tr
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1077t⟩
theorem c1077tl_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tl.values = true := by
  decide +kernel
theorem c1077tr_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tr.values = true := by
  decide +kernel
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1077tl c1077tr (by decide +kernel) c1077tl_closed c1077tr_closed
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 17366247227
noncomputable def c1078tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cc0f330c00c00c30c30cc03000cc0000030000003030cc0
noncomputable def c1078tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f300ffc3cf20c3383cce003c830f2300c4033130cc40cf2
noncomputable def c1078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1078tl c1078tr
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1078t⟩
theorem c1078tl_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078tl.values = true := by
  decide +kernel
theorem c1078tr_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078tr.values = true := by
  decide +kernel
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 2) c1078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1078tl c1078tr (by decide +kernel) c1078tl_closed c1078tr_closed
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 17375847227
noncomputable def c1079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333bccec3c8cf2f3c8031c0c4ccc000300cf3300f2
noncomputable def c1079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f0fff3ff0cff33fcfccff3ffccf3f
noncomputable def c1079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1079tl c1079tr
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1079t⟩
theorem c1079tl_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tl.values = true := by
  decide +kernel
theorem c1079tr_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tr.values = true := by
  decide +kernel
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1079tl c1079tr (by decide +kernel) c1079tl_closed c1079tr_closed
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 17382247227
noncomputable def c1080tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3c8c3100c7031f0c7c0c333300c00030003033ccc
noncomputable def c1080tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff3fcfff3cfffcfe0fcf0fef3c80fe33fb3f3
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1080t⟩
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tl.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tr.values = true := by
  decide +kernel
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 17398247227
noncomputable def c1081tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x31c0c4fcc0f333ccff330cc333300c000000c0333ccc
noncomputable def c1081tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff3fcfff3cfffcfe0fcfcf2c3c8cf233fb3f3
noncomputable def c1081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1081tl c1081tr
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1081t⟩
theorem c1081tl_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tl.values = true := by
  decide +kernel
theorem c1081tr_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081tr.values = true := by
  decide +kernel
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 1) c1081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1081tl c1081tr (by decide +kernel) c1081tl_closed c1081tr_closed
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 18627063227
noncomputable def c1082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8cf23037c0d03cbccc00c700c0003c003333031
noncomputable def c1082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcfffff3f0ff3f3f0cc3f33fcccff
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1082t⟩
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tl.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tr.values = true := by
  decide +kernel
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 18627079227
noncomputable def c1083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf203cb0f2303400dc037c0d00c4cccf333c000000c00c033031
noncomputable def c1083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ffffcf3f33fcfc3300cf0330fcfc3f
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1083t⟩
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tl.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tr.values = true := by
  decide +kernel
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 18627103227
noncomputable def c1084tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300d000c4c03100034c00c000030000fc00030cc
noncomputable def c1084tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcf03f0c3fff033fc03400f20c3c803f3
noncomputable def c1084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61453) c1084tl c1084tr
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3300), c1084t⟩
theorem c1084tl_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tl.values = true := by
  decide +kernel
theorem c1084tr_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084tr.values = true := by
  decide +kernel
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 2) c1084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61453) c1084tl c1084tr (by decide +kernel) c1084tl_closed c1084tr_closed
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 18627119227
noncomputable def c1085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c8c33c3cbc0d03c8cf2c0c7ccc00c700c0003c003330c0d
noncomputable def c1085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff30fc03fc0fcff30fcf3f3ffcfc3f
noncomputable def c1085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1085tl c1085tr
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1085t⟩
theorem c1085tl_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tl.values = true := by
  decide +kernel
theorem c1085tr_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085tr.values = true := by
  decide +kernel
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1085tl c1085tr (by decide +kernel) c1085tl_closed c1085tr_closed
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 18627135227
noncomputable def c1086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8cf230f7c3d03cbccc00c700c0003c003333031
noncomputable def c1086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcfffff3f0ff3f3f0cc3f33fcccff
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1086t⟩
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tl.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tr.values = true := by
  decide +kernel
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 18627151227
noncomputable def c1087tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f233cbc3230f7c3d03cbccc00c700c0003c003333031
noncomputable def c1087tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcfffff3f0ff3f3f0cc3f33fcccff
noncomputable def c1087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1087tl c1087tr
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1087t⟩
theorem c1087tl_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tl.values = true := by
  decide +kernel
theorem c1087tr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tr.values = true := by
  decide +kernel
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1087tl c1087tr (by decide +kernel) c1087tl_closed c1087tr_closed
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 18627159227
noncomputable def c1088tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8cf230f7c3d03cbccc00c700c0003c003333031
noncomputable def c1088tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcfffff3f0ff3f3f0cc3f33fcccff
noncomputable def c1088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1088tl c1088tr
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1088t⟩
theorem c1088tl_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tl.values = true := by
  decide +kernel
theorem c1088tr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tr.values = true := by
  decide +kernel
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1088tl c1088tr (by decide +kernel) c1088tl_closed c1088tr_closed
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 18627175227
noncomputable def c1089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f230f4031c0c7c3d33300ccc33000c0003c00c033ccc
noncomputable def c1089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcffcff3ffcc3f3f3cbc33cfcfc3f
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1089t⟩
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tl.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tr.values = true := by
  decide +kernel
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 18627183227
noncomputable def c1090tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x98e38c56870000969f8e38d4140000090000856871861860000000a0800000000000008021757340000002000096940000002820000968000009414
noncomputable def c1090tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x2534d38e38cf691000094e38e33da440094d38e38cf691134d369f8e38d43c5184da00000a50f0025369f8e38d43c2534da7e38e350f1a5184c000a3da44
noncomputable def c1090tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1751237249535576616) c1090tlll c1090tllr
noncomputable def c1090tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x51861800000a3d8400217400027e35d51885d00009f8d74000968000028f510217570000027cd5885d5c000009f355184da00000a3d4400000000000850125369409f8e3623134da5027e38d88c4da5180027e3623146186000000987c69461800009f6230969460009f8d88c00969409f8e36230000001f8e38c501
noncomputable def c1090tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1390826011875334724) c1090tll c1090tlr
noncomputable def c1090trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x851c0896946027e38e3854da51809f8e38e15a51884009f8e3752536947e38e33d8534da51f8e38cf610000210027e38dd400000027e38e385
noncomputable def c1090trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x2147240c000024000a3d16a69461300028f45a934d36a38e33d15200025a8e38cf454802536a38e33d1522534da8e38cf4549a51860000a3d162
noncomputable def c1090trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 152709449474) c1090trll c1090trlr
noncomputable def c1090trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x4d34d38e33d14dac02534e38cf4536b2534d38e33d14dac00002638cf4536b25a51800a3d14d8d369460028f453630002538e33d14dac969460028f4614f00002100028f751da51884000a3dd4700085d00000a5cfc000000028f4612702175700000034ad885d5c000000d2b51885d00000a5cfd369460028f4614f
noncomputable def c1090tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 152678025475) c1090trl c1090trr
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 10596129086951265) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 4 6 0x7e38e309f8e30027e300009f8e38cf00028f00000a8e38c5000085000002000000), (unpackWindows 25 4 6 0x69462100002151885d00085d5184da4d34da2534da0094da00025a5186186946184da51825a5186217570217574d36942536940096946946134d34d32534d30094d3000253000009000000), c1090t⟩
theorem c1090tlll_closed : every (GhostNGram.checkLocal c1090M c1090S 3) c1090tlll.values = true := by
  decide +kernel
theorem c1090tllr_closed : every (GhostNGram.checkLocal c1090M c1090S 3) c1090tllr.values = true := by
  decide +kernel
theorem c1090tll_closed : every (GhostNGram.checkLocal c1090M c1090S 3) c1090tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1751237249535576616) c1090tlll c1090tllr (by decide +kernel) c1090tlll_closed c1090tllr_closed
theorem c1090tlr_closed : every (GhostNGram.checkLocal c1090M c1090S 3) c1090tlr.values = true := by
  decide +kernel
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 3) c1090tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1390826011875334724) c1090tll c1090tlr (by decide +kernel) c1090tll_closed c1090tlr_closed
theorem c1090trll_closed : every (GhostNGram.checkLocal c1090M c1090S 3) c1090trll.values = true := by
  decide +kernel
theorem c1090trlr_closed : every (GhostNGram.checkLocal c1090M c1090S 3) c1090trlr.values = true := by
  decide +kernel
theorem c1090trl_closed : every (GhostNGram.checkLocal c1090M c1090S 3) c1090trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 152709449474) c1090trll c1090trlr (by decide +kernel) c1090trll_closed c1090trlr_closed
theorem c1090trr_closed : every (GhostNGram.checkLocal c1090M c1090S 3) c1090trr.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 3) c1090tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 152678025475) c1090trl c1090trr (by decide +kernel) c1090trl_closed c1090trr_closed
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 3) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 10596129086951265) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 18627199227
noncomputable def c1091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cbc33c3cbc3d03c8cf2c0c7ccc00c700c0003c003330c3d
noncomputable def c1091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffc3f03ffff3cfccff330ff0ff
noncomputable def c1091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c1091tl c1091tr
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1091t⟩
theorem c1091tl_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tl.values = true := by
  decide +kernel
theorem c1091tr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tr.values = true := by
  decide +kernel
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c1091tl c1091tr (by decide +kernel) c1091tl_closed c1091tr_closed
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 21187047227
noncomputable def c1092tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccc30030cf0c0c3300fc0000030000c0f030fc0
noncomputable def c1092tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff033c83cf200fcc00f2300c40f3133cc430f2
noncomputable def c1092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c1092tl c1092tr
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1092t⟩
theorem c1092tl_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092tl.values = true := by
  decide +kernel
theorem c1092tr_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092tr.values = true := by
  decide +kernel
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 2) c1092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c1092tl c1092tr (by decide +kernel) c1092tl_closed c1092tr_closed
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 22467047227
noncomputable def c1093tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x258a35f7934a4a205368f258a000a934c52400014a251a000a9349468d7de4d00048045a1c0012fb9687009a00029140000000040134900005080268d7de4523490000528
noncomputable def c1093tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x251a000a6c996280029b2400035f7281c52576bf170000000228102680029b2714929afc5c4d2576bf17134929afc5ca4a2fbb68f292c3eeda3c8d24a6bf1723495dafc5c
noncomputable def c1093tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2829311072828) c1093tll c1093tlr
noncomputable def c1093trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5ca74830000a6bee9e92c3eed7d20012fbb5f4a928beed7d20000229d20c004814d7d2a4a20535f4800000453829468d7ddb2658a35f76c90000fb94e0a92c014d7d2
noncomputable def c1093trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8d2576be38f1495daf8e38d24a6be38f14929af8e34d2576be38e3495dafbc7c52576bef1f14929afbc74d24a6bef1e34929afbc74d2576bef1d34929af8e3
noncomputable def c1093tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98237351) c1093trl c1093trr
noncomputable def c1093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41395648201) c1093tl c1093tr
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1afbddaf535efbb40a6800a7dca01140010000), (unpackWindows 10 3 5 0x292c4b14946804d314946924d2549440048000), c1093t⟩
theorem c1093tll_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093tll.values = true := by
  decide +kernel
theorem c1093tlr_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093tlr.values = true := by
  decide +kernel
theorem c1093tl_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2829311072828) c1093tll c1093tlr (by decide +kernel) c1093tll_closed c1093tlr_closed
theorem c1093trl_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093trl.values = true := by
  decide +kernel
theorem c1093trr_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093trr.values = true := by
  decide +kernel
theorem c1093tr_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98237351) c1093trl c1093trr (by decide +kernel) c1093trl_closed c1093trr_closed
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 2) c1093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41395648201) c1093tl c1093tr (by decide +kernel) c1093tl_closed c1093tr_closed
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 23747047227
noncomputable def c1094tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x291a000a934001377de8723490000528c52400014a00048045a1c0000000040134900005080268000a450004b5f7a1c
noncomputable def c1094tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3148b5f7a3cc53005368f1348b5f7a3c8d22d7de8f134c014da3c4d2205368f2348814da3cc52205368f234c014da3c
noncomputable def c1094tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2854542682420) c1094tlll c1094tllr
noncomputable def c1094tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9a29afc5c4d3177de8f234c5df7a3cc53177de8f2348ddf7a3c8d30d7de8f314c35f7a3c4d2377de8f3148ddf7a3c
noncomputable def c1094tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4538202680029b2691a000a6c9a6280029b2698a3eefc5ca628a6bf17009a3eefc5ca468fbbf1700000002281
noncomputable def c1094tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2824521579612) c1094tlrl c1094tlrr
noncomputable def c1094tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1326127741500) c1094tll c1094tlr
noncomputable def c1094trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4b5f77d24d300535f4a34c014d7d2c5300535f4a348814d7d2000177dce08004814d7d24d220535f4b148814d7d2
noncomputable def c1094trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3148ddf77d2001377ddf49348ddf77d28d2377ddf4a34c35f77d28d22d7ddf4b148b5f77d24d30d7ddf4b14c35f77d2
noncomputable def c1094trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1325188216786) c1094trll c1094trlr
noncomputable def c1094trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x298a29afbc70000fbbee9c09a29afbc7a468a6bef1c0003ee74838d3177ddf4b14c5df77d20000229d20c00029afba7
noncomputable def c1094trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa628fbbe38c09a3eef8e3a468fbbe38e91a29af8e3a468fbbef1e98a3eefbc70268a6be38e98a29af8e3
noncomputable def c1094trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41405053895) c1094trrl c1094trrr
noncomputable def c1094tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1326169683922) c1094trl c1094trr
noncomputable def c1094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56587138) c1094tl c1094tr
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5df76beefbbd4d7814d001401140010000), (unpackWindows 11 3 5 0x18a6234c2698a62948d009a62918d229a440048000), c1094t⟩
theorem c1094tlll_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tlll.values = true := by
  decide +kernel
theorem c1094tllr_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tllr.values = true := by
  decide +kernel
theorem c1094tll_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2854542682420) c1094tlll c1094tllr (by decide +kernel) c1094tlll_closed c1094tllr_closed
theorem c1094tlrl_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tlrl.values = true := by
  decide +kernel
theorem c1094tlrr_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tlrr.values = true := by
  decide +kernel
theorem c1094tlr_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2824521579612) c1094tlrl c1094tlrr (by decide +kernel) c1094tlrl_closed c1094tlrr_closed
theorem c1094tl_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1326127741500) c1094tll c1094tlr (by decide +kernel) c1094tll_closed c1094tlr_closed
theorem c1094trll_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094trll.values = true := by
  decide +kernel
theorem c1094trlr_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094trlr.values = true := by
  decide +kernel
theorem c1094trl_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1325188216786) c1094trll c1094trlr (by decide +kernel) c1094trll_closed c1094trlr_closed
theorem c1094trrl_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094trrl.values = true := by
  decide +kernel
theorem c1094trrr_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094trrr.values = true := by
  decide +kernel
theorem c1094trr_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41405053895) c1094trrl c1094trrr (by decide +kernel) c1094trrl_closed c1094trrr_closed
theorem c1094tr_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1326169683922) c1094trl c1094trr (by decide +kernel) c1094trl_closed c1094trr_closed
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 2) c1094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56587138) c1094tl c1094tr (by decide +kernel) c1094tl_closed c1094tr_closed
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 25027047227
noncomputable def c1095tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300310f333cc3f330cc333300c000000c0333ccc
noncomputable def c1095tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffffffcc3ffcffc3f3cfcccf203cb0f2f3c8ff3
noncomputable def c1095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1095tl c1095tr
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1095t⟩
theorem c1095tl_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tl.values = true := by
  decide +kernel
theorem c1095tr_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095tr.values = true := by
  decide +kernel
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1095tl c1095tr (by decide +kernel) c1095tl_closed c1095tr_closed
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 1987055247
noncomputable def c1096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb031003700d3333ccc00000ccc330031
noncomputable def c1096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfcfccff333cbcf20fcfff3
noncomputable def c1096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1096tl c1096tr
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1096t⟩
theorem c1096tl_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tl.values = true := by
  decide +kernel
theorem c1096tr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tr.values = true := by
  decide +kernel
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1096tl c1096tr (by decide +kernel) c1096tl_closed c1096tr_closed
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 3267055247
noncomputable def c1097tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb00d03370cdf330031000000c3333031
noncomputable def c1097tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfcfccff333cbcf20fcfff3
noncomputable def c1097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1097tl c1097tr
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1097t⟩
theorem c1097tl_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tl.values = true := by
  decide +kernel
theorem c1097tr_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097tr.values = true := by
  decide +kernel
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1097tl c1097tr (by decide +kernel) c1097tl_closed c1097tr_closed
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 5827055247
noncomputable def c1098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2c0340f2c3c8031c0c4ccc0000c00f33000d
noncomputable def c1098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cfffcc00f0fcf3f33fcc0cf
noncomputable def c1098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1098tl c1098tr
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1098t⟩
theorem c1098tl_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tl.values = true := by
  decide +kernel
theorem c1098tr_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098tr.values = true := by
  decide +kernel
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1098tl c1098tr (by decide +kernel) c1098tl_closed c1098tr_closed
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 8387055247
noncomputable def c1099t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c30f200fcccc0d330c4c00d003c8c0310c330003103c000000c00030c00c3c000c31
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c1099t⟩
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 2) c1099t.values = true := by
  decide +kernel
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 9667055247
noncomputable def c1100tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc40031300c430cc000030000c0f003ccc
noncomputable def c1100tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c3cf200fcc30f230034cf0d003c80cf2
noncomputable def c1100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c1100tl c1100tr
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1100t⟩
theorem c1100tl_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tl.values = true := by
  decide +kernel
theorem c1100tr_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100tr.values = true := by
  decide +kernel
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 2) c1100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c1100tl c1100tr (by decide +kernel) c1100tl_closed c1100tr_closed
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 10947055247
noncomputable def c1101tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc4c03130fc430cc0000300000fc300031
noncomputable def c1101tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c03f300f3c3ff203cc800f20c3c80cf3
noncomputable def c1101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c1101tl c1101tr
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c1101t⟩
theorem c1101tl_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tl.values = true := by
  decide +kernel
theorem c1101tr_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101tr.values = true := by
  decide +kernel
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 2) c1101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c1101tl c1101tr (by decide +kernel) c1101tl_closed c1101tr_closed
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 12227055247
noncomputable def c1102tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc43ccc000c4c031c0f0033c000003000000f0030cc
noncomputable def c1102tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3c3cf203ccc03f3003c830f2300340f0d33c340cf2
noncomputable def c1102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c1102tl c1102tr
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1102t⟩
theorem c1102tl_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tl.values = true := by
  decide +kernel
theorem c1102tr_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102tr.values = true := by
  decide +kernel
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 2) c1102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c1102tl c1102tr (by decide +kernel) c1102tl_closed c1102tr_closed
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
noncomputable def c1103M : Machine 4 := unpackMachine4 14787055247
noncomputable def c1103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2c0340f2c3c80310000cccf333031
noncomputable def c1103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffff30fcf3f33fcc3ff
noncomputable def c1103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1103tl c1103tr
noncomputable def c1103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1103t⟩
theorem c1103tl_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tl.values = true := by
  decide +kernel
theorem c1103tr_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103tr.values = true := by
  decide +kernel
theorem c1103t_closed : every (GhostNGram.checkLocal c1103M c1103S 1) c1103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1103tl c1103tr (by decide +kernel) c1103tl_closed c1103tr_closed
noncomputable def c1103 : VerifiedNonhalting4 := ⟨c1103M,
  GhostNGram.check_neverHalts c1103M c1103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1103t_closed)⟩
noncomputable def c1104M : Machine 4 := unpackMachine4 16067055247
noncomputable def c1104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb00d3337ccdf330031000300c3333031
noncomputable def c1104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffcfccff333cbcf20fcfff3
noncomputable def c1104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1104tl c1104tr
noncomputable def c1104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1104t⟩
theorem c1104tl_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tl.values = true := by
  decide +kernel
theorem c1104tr_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104tr.values = true := by
  decide +kernel
theorem c1104t_closed : every (GhostNGram.checkLocal c1104M c1104S 1) c1104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1104tl c1104tr (by decide +kernel) c1104tl_closed c1104tr_closed
noncomputable def c1104 : VerifiedNonhalting4 := ⟨c1104M,
  GhostNGram.check_neverHalts c1104M c1104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1104t_closed)⟩
noncomputable def c1105M : Machine 4 := unpackMachine4 21187055247
noncomputable def c1105tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0310c3303ccc000c40fc0000030000c0f030fc0
noncomputable def c1105tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff033c83cf200fcc00f233cc4c00d33c3430f2
noncomputable def c1105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c1105tl c1105tr
noncomputable def c1105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1105t⟩
theorem c1105tl_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tl.values = true := by
  decide +kernel
theorem c1105tr_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105tr.values = true := by
  decide +kernel
theorem c1105t_closed : every (GhostNGram.checkLocal c1105M c1105S 2) c1105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c1105tl c1105tr (by decide +kernel) c1105tl_closed c1105tr_closed
noncomputable def c1105 : VerifiedNonhalting4 := ⟨c1105M,
  GhostNGram.check_neverHalts c1105M c1105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1105t_closed)⟩
noncomputable def c1106M : Machine 4 := unpackMachine4 22467055247
noncomputable def c1106tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x94d34633de6c4d34d18cf79b16920000094645a480000a519002534633de6c0002400857870000946315e1c0000000000801d7960000020025e5800002821691d00035e44
noncomputable def c1106tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x2475e0000163525379946358f4025e000096150097994635856481400000d29000000002140400006518c5014de582651923097962994648c4de58a6519232481400000d09
noncomputable def c1106tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 166670661608588) c1106tll c1106tlr
noncomputable def c1106trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x25e4633db5a2537918cf6d680000002147020000118c51c0969200003515200978000a656497966518cf917969000998115e5a400a6604591d780002656537966518cf91
noncomputable def c1106trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x134d38cf6d37b796900351760c00098cf6d37b0094e33db4dec94d38cf6d37b000023147240c0000299463275a474009945e8000900a6517a000002147240de5a409946377
noncomputable def c1106tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 339604241898330) c1106trl c1106trr
noncomputable def c1106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 339604760221245) c1106tl c1106tr
noncomputable def c1106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x6518c029900264a6510994518cf00034000a463140085000080000), (unpackWindows 14 3 6 0x79691692091d7934de25378025e5a475379625e5934d32534c0253000240000), c1106t⟩
theorem c1106tll_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106tll.values = true := by
  decide +kernel
theorem c1106tlr_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106tlr.values = true := by
  decide +kernel
theorem c1106tl_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 166670661608588) c1106tll c1106tlr (by decide +kernel) c1106tll_closed c1106tlr_closed
theorem c1106trl_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106trl.values = true := by
  decide +kernel
theorem c1106trr_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106trr.values = true := by
  decide +kernel
theorem c1106tr_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 339604241898330) c1106trl c1106trr (by decide +kernel) c1106trl_closed c1106trr_closed
theorem c1106t_closed : every (GhostNGram.checkLocal c1106M c1106S 2) c1106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 339604760221245) c1106tl c1106tr (by decide +kernel) c1106tl_closed c1106tr_closed
noncomputable def c1106 : VerifiedNonhalting4 := ⟨c1106M,
  GhostNGram.check_neverHalts c1106M c1106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1106t_closed)⟩
noncomputable def c1107M : Machine 4 := unpackMachine4 23747055247
noncomputable def c1107tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x27498151a349d1c00014a314700005284d2605468d0004c5b7a1c00000000401347000050800120116870004ddb7a1c
noncomputable def c1107tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x314c45b7a34c52716de8d134c45b7a349d3116de8d1349c5b7a344d3005468d274c0151a34c53005468d2749c5b7a34
noncomputable def c1107tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3386985749044) c1107tlll c1107tllr
noncomputable def c1107tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x293a000a8b900000008a0409a00027150268002a2e674c5db7a349d2776de8d3149ddb7a344d3176de8d314c5db7a34
noncomputable def c1107tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x453820268dbb717693a36edc5da628dbb717693a2a2dc5da4e80029d1698a000a7450268a8b717698a2a2dc5d
noncomputable def c1107tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2854542682297) c1107tlrl c1107tlrr
noncomputable def c1107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1325498333748) c1107tll c1107tlr
noncomputable def c1107trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4c5b76d24d300545b4a74c01516d2c5300545b4a74981516d2000176dce0800481516d24d260545b4b14981516d2
noncomputable def c1107trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3149ddb76d2001376ddb49349ddb76d29d2776ddb4a74c45b76d29d2716ddb4b149c5b76d24d3116ddb4b14c45b76d2
noncomputable def c1107trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1325473167058) c1107trll c1107trlr
noncomputable def c1107trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x298a2a2dbcf0000dbb6e9c09a2a2dbcfa4e8a8b6f3c00036e74839d3176ddb4b14c5db76d20000229d20c0002a2dba7
noncomputable def c1107trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa628dbb678c09a36ed9e3a4e8dbb678e93a2a2d9e3a4e8dbb6f3e98a36edbcf0268a8b678e98a2a2d9e3
noncomputable def c1107trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41396657103) c1107trrl c1107trrr
noncomputable def c1107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1326169421522) c1107trl c1107trr
noncomputable def c1107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73102210) c1107tl c1107tr
noncomputable def c1107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5db78b6e0545b76aa2d001401140010000), (unpackWindows 11 3 5 0x18a6274c2698a62949d009a62939d269a4c0048000), c1107t⟩
theorem c1107tlll_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tlll.values = true := by
  decide +kernel
theorem c1107tllr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tllr.values = true := by
  decide +kernel
theorem c1107tll_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3386985749044) c1107tlll c1107tllr (by decide +kernel) c1107tlll_closed c1107tllr_closed
theorem c1107tlrl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tlrl.values = true := by
  decide +kernel
theorem c1107tlrr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tlrr.values = true := by
  decide +kernel
theorem c1107tlr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2854542682297) c1107tlrl c1107tlrr (by decide +kernel) c1107tlrl_closed c1107tlrr_closed
theorem c1107tl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1325498333748) c1107tll c1107tlr (by decide +kernel) c1107tll_closed c1107tlr_closed
theorem c1107trll_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trll.values = true := by
  decide +kernel
theorem c1107trlr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trlr.values = true := by
  decide +kernel
theorem c1107trl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1325473167058) c1107trll c1107trlr (by decide +kernel) c1107trll_closed c1107trlr_closed
theorem c1107trrl_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trrl.values = true := by
  decide +kernel
theorem c1107trrr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trrr.values = true := by
  decide +kernel
theorem c1107trr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41396657103) c1107trrl c1107trrr (by decide +kernel) c1107trrl_closed c1107trrr_closed
theorem c1107tr_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1326169421522) c1107trl c1107trr (by decide +kernel) c1107trl_closed c1107trr_closed
theorem c1107t_closed : every (GhostNGram.checkLocal c1107M c1107S 2) c1107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73102210) c1107tl c1107tr (by decide +kernel) c1107tl_closed c1107tr_closed
noncomputable def c1107 : VerifiedNonhalting4 := ⟨c1107M,
  GhostNGram.check_neverHalts c1107M c1107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1107t_closed)⟩
noncomputable def c1108M : Machine 4 := unpackMachine4 25027055247
noncomputable def c1108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cd0034031c0c700d3f33ccc0f300cc000000c3333fcc
noncomputable def c1108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff3fcfff3cfffcf20fcf0f2cf340f233cb3f3
noncomputable def c1108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1108tl c1108tr
noncomputable def c1108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1108t⟩
theorem c1108tl_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tl.values = true := by
  decide +kernel
theorem c1108tr_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108tr.values = true := by
  decide +kernel
theorem c1108t_closed : every (GhostNGram.checkLocal c1108M c1108S 1) c1108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1108tl c1108tr (by decide +kernel) c1108tl_closed c1108tr_closed
noncomputable def c1108 : VerifiedNonhalting4 := ⟨c1108M,
  GhostNGram.check_neverHalts c1108M c1108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1108t_closed)⟩
noncomputable def c1109M : Machine 4 := unpackMachine4 707063247
noncomputable def c1109t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f30cfccf3f3f03c800f2303c803f3300340031c00c4f0cc0000030ccfc333c00d
noncomputable def c1109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1109t⟩
theorem c1109t_closed : every (GhostNGram.checkLocal c1109M c1109S 2) c1109t.values = true := by
  decide +kernel
noncomputable def c1109 : VerifiedNonhalting4 := ⟨c1109M,
  GhostNGram.check_neverHalts c1109M c1109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1109t_closed)⟩
noncomputable def c1110M : Machine 4 := unpackMachine4 1987071247
noncomputable def c1110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc80f2c0c400dc034cccf3300cc0000c0cc330031
noncomputable def c1110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfffcc3cfcf3c3f3cfcc0f333cbcf2c3ccff3
noncomputable def c1110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1110tl c1110tr
noncomputable def c1110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1110t⟩
theorem c1110tl_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tl.values = true := by
  decide +kernel
theorem c1110tr_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110tr.values = true := by
  decide +kernel
theorem c1110t_closed : every (GhostNGram.checkLocal c1110M c1110S 1) c1110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1110tl c1110tr (by decide +kernel) c1110tl_closed c1110tr_closed
noncomputable def c1110 : VerifiedNonhalting4 := ⟨c1110M,
  GhostNGram.check_neverHalts c1110M c1110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1110t_closed)⟩
noncomputable def c1111M : Machine 4 := unpackMachine4 5827071247
noncomputable def c1111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cbcf203cb00d00cb0f2c0c7ccc00c4c0c0000c00333000d
noncomputable def c1111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf033f0cfcf3cff3ffcc3f303cf0f3cfcc00f
noncomputable def c1111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1111tl c1111tr
noncomputable def c1111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1111t⟩
theorem c1111tl_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tl.values = true := by
  decide +kernel
theorem c1111tr_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111tr.values = true := by
  decide +kernel
theorem c1111t_closed : every (GhostNGram.checkLocal c1111M c1111S 1) c1111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1111tl c1111tr (by decide +kernel) c1111tl_closed c1111tr_closed
noncomputable def c1111 : VerifiedNonhalting4 := ⟨c1111M,
  GhostNGram.check_neverHalts c1111M c1111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1111t_closed)⟩
noncomputable def c1112M : Machine 4 := unpackMachine4 8387071247
noncomputable def c1112tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1257e194134995f8a2c0027b7e28b1349edf8a2c001381168713498000a2c000000004000006df81000012011687000995f8a2c
noncomputable def c1112tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x13a3f6fde10000fc32c9413a00afde1a4e802bf78409a0002815a4e80000a0400000022810000fc08a0409a3f02815
noncomputable def c1112tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1323271760) c1112tll c1112tlr
noncomputable def c1112trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x995fb7d2002c57e16c800b6df85b24d260015f4934815f858a00000114e0800060453824d2000016293486df858a
noncomputable def c1112trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3f0b9db026802bf13c0003f6fc4f0268fdbf13c09a000b9c30027b7edf49349edfb7d20000229d20c09a3f0b9c3
noncomputable def c1112tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1325423114194) c1112trl c1112trr
noncomputable def c1112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2833134321121) c1112tl c1112tr
noncomputable def c1112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xdbf657ef6fc15f87ede02bf0228045000afc080010000), (unpackWindows 5 3 5 0x1344d26004c0048000), c1112t⟩
theorem c1112tll_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tll.values = true := by
  decide +kernel
theorem c1112tlr_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tlr.values = true := by
  decide +kernel
theorem c1112tl_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1323271760) c1112tll c1112tlr (by decide +kernel) c1112tll_closed c1112tlr_closed
theorem c1112trl_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112trl.values = true := by
  decide +kernel
theorem c1112trr_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112trr.values = true := by
  decide +kernel
theorem c1112tr_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1325423114194) c1112trl c1112trr (by decide +kernel) c1112trl_closed c1112trr_closed
theorem c1112t_closed : every (GhostNGram.checkLocal c1112M c1112S 2) c1112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2833134321121) c1112tl c1112tr (by decide +kernel) c1112tl_closed c1112tr_closed
noncomputable def c1112 : VerifiedNonhalting4 := ⟨c1112M,
  GhostNGram.check_neverHalts c1112M c1112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1112t_closed)⟩
noncomputable def c1113M : Machine 4 := unpackMachine4 10947071247
noncomputable def c1113tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x9936edbd100000114e0809900adbd100000008a0409900027150264da36f44004ddb491c4ca200024b000495b491c00000000400004804591c001346d24725190000281
noncomputable def c1113tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x99000b8bb026402b691c000368da270000229d20c00036874830000dbb689c00495b76ca001346ddb2932880056ca000176d0e09327000058a001256d1b28004ddb76ca
noncomputable def c1113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 85672834) c1113tl c1113tr
noncomputable def c1113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5db7a36e56deeda51b42b68dbb5b4680ad008a00140010000), (unpackWindows 4 3 5 0x26499440048000), c1113t⟩
theorem c1113tl_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tl.values = true := by
  decide +kernel
theorem c1113tr_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113tr.values = true := by
  decide +kernel
theorem c1113t_closed : every (GhostNGram.checkLocal c1113M c1113S 2) c1113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 85672834) c1113tl c1113tr (by decide +kernel) c1113tl_closed c1113tr_closed
noncomputable def c1113 : VerifiedNonhalting4 := ⟨c1113M,
  GhostNGram.check_neverHalts c1113M c1113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1113t_closed)⟩
noncomputable def c1114M : Machine 4 := unpackMachine4 14787071247
noncomputable def c1114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f233cb00d00c80f2f3300310000c0c3333031
noncomputable def c1114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffcfccff303cf0f30fcfff3
noncomputable def c1114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1114tl c1114tr
noncomputable def c1114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1114t⟩
theorem c1114tl_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tl.values = true := by
  decide +kernel
theorem c1114tr_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114tr.values = true := by
  decide +kernel
theorem c1114t_closed : every (GhostNGram.checkLocal c1114M c1114S 1) c1114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1114tl c1114tr (by decide +kernel) c1114tl_closed c1114tr_closed
noncomputable def c1114 : VerifiedNonhalting4 := ⟨c1114M,
  GhostNGram.check_neverHalts c1114M c1114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1114t_closed)⟩
noncomputable def c1115M : Machine 4 := unpackMachine4 18627071247
noncomputable def c1115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c80f2c3c80323037c0dc0cb031f330031f030000f000c0c333300d
noncomputable def c1115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffff3ff3fffcfff0fccff0ffcff30fcf3f333cfc3303cf0f3f3cfff3
noncomputable def c1115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1115tl c1115tr
noncomputable def c1115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1115t⟩
theorem c1115tl_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tl.values = true := by
  decide +kernel
theorem c1115tr_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115tr.values = true := by
  decide +kernel
theorem c1115t_closed : every (GhostNGram.checkLocal c1115M c1115S 1) c1115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1115tl c1115tr (by decide +kernel) c1115tl_closed c1115tr_closed
noncomputable def c1115 : VerifiedNonhalting4 := ⟨c1115M,
  GhostNGram.check_neverHalts c1115M c1115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1115t_closed)⟩
noncomputable def c1116M : Machine 4 := unpackMachine4 707079247
noncomputable def c1116tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c00d003cb000dc00c4000d30034f0ccfc33030cc000003000cc3300031
noncomputable def c1116tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfcff3f3f0fcc33f3ccfcc03f3c0fcc0033303cbc0f2c00ccc3f3
noncomputable def c1116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1116tl c1116tr
noncomputable def c1116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1116t⟩
theorem c1116tl_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116tl.values = true := by
  decide +kernel
theorem c1116tr_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116tr.values = true := by
  decide +kernel
theorem c1116t_closed : every (GhostNGram.checkLocal c1116M c1116S 2) c1116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1116tl c1116tr (by decide +kernel) c1116tl_closed c1116tr_closed
noncomputable def c1116 : VerifiedNonhalting4 := ⟨c1116M,
  GhostNGram.check_neverHalts c1116M c1116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1116t_closed)⟩
noncomputable def c1117M : Machine 4 := unpackMachine4 707095247
noncomputable def c1117t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf00d03c80310000c00333000d
noncomputable def c1117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1117t⟩
theorem c1117t_closed : every (GhostNGram.checkLocal c1117M c1117S 1) c1117t.values = true := by
  decide +kernel
noncomputable def c1117 : VerifiedNonhalting4 := ⟨c1117M,
  GhostNGram.check_neverHalts c1117M c1117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1117t_closed)⟩
noncomputable def c1118M : Machine 4 := unpackMachine4 710303247
noncomputable def c1118t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c0340f20338031000000c3330c31
noncomputable def c1118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1118t⟩
theorem c1118t_closed : every (GhostNGram.checkLocal c1118M c1118S 1) c1118t.values = true := by
  decide +kernel
noncomputable def c1118 : VerifiedNonhalting4 := ⟨c1118M,
  GhostNGram.check_neverHalts c1118M c1118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1118t_closed)⟩
noncomputable def c1119M : Machine 4 := unpackMachine4 713503247
noncomputable def c1119t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c0340f20338c310000ccc00c400d
noncomputable def c1119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1119t⟩
theorem c1119t_closed : every (GhostNGram.checkLocal c1119M c1119S 1) c1119t.values = true := by
  decide +kernel
noncomputable def c1119 : VerifiedNonhalting4 := ⟨c1119M,
  GhostNGram.check_neverHalts c1119M c1119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1119t_closed)⟩
noncomputable def c1120M : Machine 4 := unpackMachine4 726303247
noncomputable def c1120t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf30d03c80ce00c4c310000300333300d
noncomputable def c1120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1120t⟩
theorem c1120t_closed : every (GhostNGram.checkLocal c1120M c1120S 1) c1120t.values = true := by
  decide +kernel
noncomputable def c1120 : VerifiedNonhalting4 := ⟨c1120M,
  GhostNGram.check_neverHalts c1120M c1120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1120t_closed)⟩
noncomputable def c1121M : Machine 4 := unpackMachine4 729503247
noncomputable def c1121t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf30d03c80ce30c43310000ccc00c700d
noncomputable def c1121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1121t⟩
theorem c1121t_closed : every (GhostNGram.checkLocal c1121M c1121S 1) c1121t.values = true := by
  decide +kernel
noncomputable def c1121 : VerifiedNonhalting4 := ⟨c1121M,
  GhostNGram.check_neverHalts c1121M c1121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1121t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part083
