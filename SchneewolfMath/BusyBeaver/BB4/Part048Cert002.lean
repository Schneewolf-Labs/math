import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part048
noncomputable def c252M : Machine 4 := unpackMachine4 25408788427
noncomputable def c252tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa5a80022d1005a2233b44b52c000108005a0008b44a2e80022d12d4580004202d2c0001080b4580004200000000040000280004085d16000108174b0000420
noncomputable def c252tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x174b0111a4cb52c04469317458111a4cb5160446930b4b0111a4ca5a938ced100028111a4ca5a888ced1005a4e33b44a2e938ced10b458111a4c
noncomputable def c252tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2798743927620) c252tlll c252tllr
noncomputable def c252tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x88cde540004e33795000088cca040004e3328100000021e5574b4671a4cb52d19c6932d45c671a4c2d1719c6931745c671a4c2d2d19c69300000002281
noncomputable def c252tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28ba00085d9a5a800217668ba4e337ada5a938cdeb405a00085d9a2e888cdeb696a22337ada2e80021eb696a00087ad016888cdeb405a4e337ad
noncomputable def c252tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24159225773) c252tlrl c252tlrr
noncomputable def c252tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744954444) c252tll c252tlr
noncomputable def c252trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb516043d948b4b010f652000a043d948b45810f6525d16043d94a96a4e335d90000043cc0805a4e335d9a2e888cd76696a22335d9a2e938cd764000466f302
noncomputable def c252trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x467199b000a04466cd74b466f652b52d19bd948000011199b5d1719bd94ad45c66f652b52c043d948002c66f6522d1719bd948b4b466f652
noncomputable def c252trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1600681735762) c252trll c252trlr
noncomputable def c252trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5d2d19c66ced4b46719b35d1719c66ced45c6719b32d2d19c66ced4b01119b3000b19c66ccb4b01119b35d1604466ced4581119b35d2c04466ccb45c6719b3
noncomputable def c252trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x28b64e338bfa59938ce2fe96622338bf000d38ce2fc0564e338bf000c88ce2fc05622338bf015800222fe8b600088bfa59800222fe8b622338bf
noncomputable def c252trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805341375) c252trrl c252trrr
noncomputable def c252tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 774571628979) c252trl c252trr
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24195053017) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2719a2338ce204440040000), (unpackWindows 11 3 5 0x16a5974b1696a5a945d005a5a8b5d165a2c0028000), c252t⟩
theorem c252tlll_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tlll.values = true := by
  decide +kernel
theorem c252tllr_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tllr.values = true := by
  decide +kernel
theorem c252tll_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2798743927620) c252tlll c252tllr (by decide +kernel) c252tlll_closed c252tllr_closed
theorem c252tlrl_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tlrl.values = true := by
  decide +kernel
theorem c252tlrr_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tlrr.values = true := by
  decide +kernel
theorem c252tlr_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24159225773) c252tlrl c252tlrr (by decide +kernel) c252tlrl_closed c252tlrr_closed
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744954444) c252tll c252tlr (by decide +kernel) c252tll_closed c252tlr_closed
theorem c252trll_closed : every (GhostNGram.checkLocal c252M c252S 2) c252trll.values = true := by
  decide +kernel
theorem c252trlr_closed : every (GhostNGram.checkLocal c252M c252S 2) c252trlr.values = true := by
  decide +kernel
theorem c252trl_closed : every (GhostNGram.checkLocal c252M c252S 2) c252trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1600681735762) c252trll c252trlr (by decide +kernel) c252trll_closed c252trlr_closed
theorem c252trrl_closed : every (GhostNGram.checkLocal c252M c252S 2) c252trrl.values = true := by
  decide +kernel
theorem c252trrr_closed : every (GhostNGram.checkLocal c252M c252S 2) c252trrr.values = true := by
  decide +kernel
theorem c252trr_closed : every (GhostNGram.checkLocal c252M c252S 2) c252trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805341375) c252trrl c252trrr (by decide +kernel) c252trrl_closed c252trrr_closed
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 2) c252tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 774571628979) c252trl c252trr (by decide +kernel) c252trl_closed c252trr_closed
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 2) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24195053017) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 25408788447
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff40c2c0f70fd0ff40310fc4ccc0000c003f3003d
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc0ffc3fc3f33fcc0f30f08fc233cc03f
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 25408788487
noncomputable def c254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0803d0ff40c23f300310000c0033303f1
noncomputable def c254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f33cc3f33fcf03f
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c254t⟩
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tl.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tr.values = true := by
  decide +kernel
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 25408788687
noncomputable def c255tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3083f100f4ffc0000c0033f0031
noncomputable def c255tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0fcc03ff0ffcff
noncomputable def c255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c255tl c255tr
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c255t⟩
theorem c255tl_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tl.values = true := by
  decide +kernel
theorem c255tr_closed : every (GhostNGram.checkLocal c255M c255S 1) c255tr.values = true := by
  decide +kernel
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c255tl c255tr (by decide +kernel) c255tl_closed c255tr_closed
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 132788427
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33830330f40f100f40c200c400c3030c000003000f000c31
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 135988427
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce0c0cc3d03c403d0308c0c00c4c000003000f000c31
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 139188427
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0c0ce000c0c230f400200380f100c4c31f000000c000c00303003d
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 148788427
noncomputable def c259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc03030f00fc030c0f00030000030003003300
noncomputable def c259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf3d03080ce03c403d00c4c313cc4c3d
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c259t⟩
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tl.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 1) c259tr.values = true := by
  decide +kernel
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 151988427
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3030f0cc300cc0f3033003c00c000003000f003f00
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0c0c33d3cf40c203c403d30c43313cc4c3d
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 1) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 155188427
noncomputable def c261tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0c00c7cc0c300cc030333003c00c000003000f003f00
noncomputable def c261tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3030c080c20338c3d0cf40f10cc4f3100f4f3d
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c261t⟩
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tl.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 1) c261tr.values = true := by
  decide +kernel
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 158388427
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce0c0cc3d03c403d0308c0c00c4c000003000f000c31
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 164788427
noncomputable def c263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0c0cc3d03c403d0308c0c00c4c000003000f000c31
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c263t⟩
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  decide +kernel
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 167988427
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0c0cc3d03c403d0308c0c00c4c000003000f000c31
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 180788427
noncomputable def c265tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc430313cf00300c0fc3003c030f00300000000c0003c00033c0
noncomputable def c265tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f80303003080cc2003f8303d03cf40cf10fcc400f1000f43f3d
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 2 3 2 0xc0), c265t⟩
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tl.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tr.values = true := by
  decide +kernel
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 2) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 1409588447
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc40f100c70310cc4cc03030f000000c000300f0c
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f30f0c0f3033c0c0c2c30833d00f703dccf4cc2
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 2689588447
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40f1c3c40310000c003033031
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3cf030c3c303030b0c2330b303
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 3969588447
noncomputable def c268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40f1c3c40310000c003033031
noncomputable def c268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3cf030c3c303030b0c2330b303
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c268t⟩
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tl.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 1) c268tr.values = true := by
  decide +kernel
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 5249588447
noncomputable def c269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f100f40310000c003033031
noncomputable def c269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3c0c30c3f303c308cc20c0cf03
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c269t⟩
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tl.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tr.values = true := by
  decide +kernel
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 7809588447
noncomputable def c270tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3033c00ccc000c00000003000cc0003c00
noncomputable def c270tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c7330c000c73c0c0c033300c0f030330c
noncomputable def c270tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212160) c270tll c270tlr
noncomputable def c270trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330f4003d300f40cf130cc400f1303c4ccf1
noncomputable def c270trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c3c030300c3c3cc20030830c2cc30b3cc2
noncomputable def c270tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c270trl c270trr
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c270t⟩
theorem c270tll_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tll.values = true := by
  decide +kernel
theorem c270tlr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tlr.values = true := by
  decide +kernel
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212160) c270tll c270tlr (by decide +kernel) c270tll_closed c270tlr_closed
theorem c270trl_closed : every (GhostNGram.checkLocal c270M c270S 2) c270trl.values = true := by
  decide +kernel
theorem c270trr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270trr.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 2) c270tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c270trl c270trr (by decide +kernel) c270trl_closed c270trr_closed
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 2) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 9089588447
noncomputable def c271tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x10ee4726400045d2da10000002a25400dda2ee4800000008a040040151c9902331772913346c6d1b380232002a9100028000508000000004033468000100cd1a0146ce000d8a2ee48
noncomputable def c271tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1028ba59c0045a2e9670000a89900c08c805175202331b45d48000722640300000544c0919a0a2e6f1466968b9bc519a5a368b54668000a2d519a0a368b5000117723b40003b91302
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1209570166441) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x8bb968d851b3b918da20544028da2e145c00280010000), (unpackWindows 4 3 5 0x2328cd00040000), c271t⟩
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tl.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tr.values = true := by
  decide +kernel
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 2) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1209570166441) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 10369588447
noncomputable def c272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccf703d0cf70f1ccc40f100f70313c3003133000003000f003030331
noncomputable def c272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x330fc03c30f3c0c303cc0c00fc00ccc2000c0c2c008c02c308c03
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c272t⟩
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tl.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tr.values = true := by
  decide +kernel
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 11649588447
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f100f7331c0c433103c4c0c3c30f000000c003300031
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fcc3f303300c3033c0ccc2000c0c20cf733dc30b003
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 14209588447
noncomputable def c274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c4031c0c73313300c0c0000c003c00f0c
noncomputable def c274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fccfc303cc0cf03030b0c2c0f433dccf4cc2
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c274t⟩
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tl.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tr.values = true := by
  decide +kernel
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 15489588447
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf703dc3c4cf1f3c4031c0c4c0c0000c00f0300f1
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfff030cff33f0c0f303c308cc2f308f03
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 16769588447
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40f1c3c40310000c003033031
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfcf030cfc303030b0c2330b303
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 18049588447
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f100f40310000c003033031
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfccc30cff303c308cc20c0cf03
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 20609588447
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf1300c40331ccc33300c0cc300031cf3000cc00f30330000000030000c300300c
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc33f00c0c033f0f30b30c20330b3cc200308033d30cf4003d033c4ccf1300f430c2
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 2) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 21889588447
noncomputable def c279tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdbde29c395008c800ab4c7bde29c3951fcc8002b4c000000004033668000100000a00014237cc8002b4c
noncomputable def c279tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x466c000a6d40004e15da1466c0001aa4000000a995003629c39500000002281e66c0001a240040153c99
noncomputable def c279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 117988331092) c279tll c279tlr
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6f829c2b9defe0a70ae7dbf829c2b9c0002a664037f32014e16b7cc805385a001029c2b9c000015330206df3855fc400dce157f17bdf3855fc5efe0053cc1dbf8014f3041be0053cc1dbdf3855fc408c805385a
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3958617680309) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xa9805314e000280010000), (unpackWindows 14 3 5 0x1be6dfc7bf8006f7ccbf990233ccd919b036fdbdef7bc0040000), c279t⟩
theorem c279tll_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tll.values = true := by
  decide +kernel
theorem c279tlr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tlr.values = true := by
  decide +kernel
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 117988331092) c279tll c279tlr (by decide +kernel) c279tll_closed c279tlr_closed
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 2) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3958617680309) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 23169588447
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c4031c0c73313300c0c0000c003c00f0c
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fccfc303cc0cf03030b0c2c0f433dccf4cc2
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 24449588447
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3dc0f40f1c0c7331c3c4c0c3c30f000000c003300031
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33f030f0c3330c303cc0f0c2ccf40c23308f03
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 1409588467
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c403dccc70310cc40f13c30cc03030f000000c000300031
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fcc3f303300c3033c0c0c2c30b0020cf733dcc08cc2
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 2689588467
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f100f40310000c003033031
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330fcc0cf030c3cc03030b0c23308303
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 3969588467
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f100f40310000c003033031
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330fcc0cf030c3cc03030b0c23308303
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 5249588467
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00b0f100f703d00c70310000c0030300f1
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f3c0c0c30c3c303c308cc2300f303
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c285t⟩
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tl.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tr.values = true := by
  decide +kernel
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 7809588467
noncomputable def c286tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300ccc0333300cc3033cc0030003c00000003000cc0033c00
noncomputable def c286tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf1333c4c331003c4c0f1000c4c031cf030330cccc30cc31
noncomputable def c286tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c286tll c286tlr
noncomputable def c286trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c23330800c23030830c230008cc02300f4cc3d30cf4c302
noncomputable def c286trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c3c3303ccc0c030f0f00f3c03cf3083003cc00c0303
noncomputable def c286tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c286trl c286trr
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c286t⟩
theorem c286tll_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tll.values = true := by
  decide +kernel
theorem c286tlr_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tlr.values = true := by
  decide +kernel
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c286tll c286tlr (by decide +kernel) c286tll_closed c286tlr_closed
theorem c286trl_closed : every (GhostNGram.checkLocal c286M c286S 2) c286trl.values = true := by
  decide +kernel
theorem c286trr_closed : every (GhostNGram.checkLocal c286M c286S 2) c286trr.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c286trl c286trr (by decide +kernel) c286trl_closed c286trr_closed
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 2) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 9089588467
noncomputable def c287tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xcbb20146dc000d8a3cf48003768f3d2008c800aa44000000004032ec8000100000a000142008cc79ea44
noncomputable def c287tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x465d68f32c51970000cb1465c28f32c400473d1c9900000008a04000000a895001005472640004792da1
noncomputable def c287tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3499533081456) c287tll c287tlr
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1168f259c08cc78c753001028f259c0007a26403466968f19e80002a2640302320031d4c08cc6d1e3a466800018a808c8051e3a00000544c091970a368e5465d68da394000479e8ed0001cf44c0919a0a3c67a
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1208764868837) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x8f3d68f051e5a36146dcf46368815100a200280010000), (unpackWindows 4 3 5 0x2328cb80040000), c287t⟩
theorem c287tll_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tll.values = true := by
  decide +kernel
theorem c287tlr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tlr.values = true := by
  decide +kernel
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3499533081456) c287tll c287tlr (by decide +kernel) c287tll_closed c287tlr_closed
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 2) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1208764868837) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 10369588467
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccf703d0cf70f1ccc40f100f70313c3003133000003000f003030331
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3f00f0c3cf030c0f303003f0033308003030b002300b302c308c03
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 11649588467
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf703d03c4331ccc70f100c4c0c3c30f000000c003303031
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f30fcc0cc030c0cf03000f0c2330b302ccf7002030b003
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 14209588467
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3dc0f40f1c0c7331c3c4c0c3c30f000000c003300031
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33f0c0f3033c0f0c2330b302ccf70020308c03
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 15489588467
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303dc00bcf1c3c4cf100f4031c0c4c0c0000c00f0300f1
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33f3c0ff03ccffc030c0fcc2c308cc2300f303
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 16769588467
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f100f40310000c003033031
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333fcc0cf030cfcc03030b0c23308303
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 18049588467
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00b0f100f703d00c70310000c0030300f1
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f3c0ccc30cfc303c308cc2300f303
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 20609588467
noncomputable def c294tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3300c0f3033cc00c03030c0000003000cc0000cc0
noncomputable def c294tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3d303c40cf1333c40331ccc300031300c400f1
noncomputable def c294tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c294tll c294tlr
noncomputable def c294trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccc20c30b30c20330800c200cf4c33d30008c0c2
noncomputable def c294trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cff330300cfc0303cf3083003cc00c3303
noncomputable def c294tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c294trl c294trr
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c294t⟩
theorem c294tll_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tll.values = true := by
  decide +kernel
theorem c294tlr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tlr.values = true := by
  decide +kernel
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c294tll c294tlr (by decide +kernel) c294tll_closed c294tlr_closed
theorem c294trl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294trl.values = true := by
  decide +kernel
theorem c294trr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294trr.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c294trl c294trr (by decide +kernel) c294trl_closed c294trr_closed
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 2) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 21889588467
noncomputable def c295tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2281003628f3d301bd8a3cf4cdef628f3d336eb8002a4400000000402eeb8000100000a000142008b800aa44
noncomputable def c295tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x45dc000a3741bdc793db9def71e4f6e5d770000bb100100546e640004793da145dc0002ec400dc793db9
noncomputable def c295tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 43157) c295tll c295tlr
noncomputable def c295trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x37bf0051c72022e01478eb6eb8051e3a06fc01471c9d7a000060a06dc0146f877b70051be100000544c0917a000062a
noncomputable def c295trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdef628e1dec00d8a3877b06f628e1dec1b70a3c9df022e0031d4f6eb800c753001028f277f7b70a3c9df
noncomputable def c295tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 44196867) c295trl c295trr
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2024808655069) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x51e015100a200280010000), (unpackWindows 11 3 5 0x1bdec1bd801bdbae045f7b7036e75dc8bb80040000), c295t⟩
theorem c295tll_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tll.values = true := by
  decide +kernel
theorem c295tlr_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tlr.values = true := by
  decide +kernel
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 43157) c295tll c295tlr (by decide +kernel) c295tll_closed c295tlr_closed
theorem c295trl_closed : every (GhostNGram.checkLocal c295M c295S 2) c295trl.values = true := by
  decide +kernel
theorem c295trr_closed : every (GhostNGram.checkLocal c295M c295S 2) c295trr.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 44196867) c295trl c295trr (by decide +kernel) c295trl_closed c295trr_closed
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 2) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2024808655069) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 23169588467
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3dc0f40f1c0c7331c3c4c0c3c30f000000c003300031
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33f0c0f3033c0f0c2330b302ccf70020308c03
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 24449588467
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f433dc3c733103c403d00c4c0c3c30f000000c003303031
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff33fc30cf03030ccc30c0ccc2300c0c2c00b302c30b303
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 129588487
noncomputable def c298tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf400f1c03c4c0f1cc03000310000030000c0330031
noncomputable def c298tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33303c0c0cc3030cc0cc0030030b00c2303080303
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c298t⟩
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tl.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tr.values = true := by
  decide +kernel
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 167988567
noncomputable def c299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfe0c0c0c200f4c3d00f803130c7c000000c0030300f1
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c299t⟩
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  decide +kernel
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 18049588587
noncomputable def c300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30b0f100f703d00c70310000c0030300f1
noncomputable def c300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc03fc0fc33fcc0cf033308c030c0ccc3
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c300t⟩
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tl.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tr.values = true := by
  decide +kernel
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 132788627
noncomputable def c301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33830300f4c3d0308c3c00c7c000000c0000f00f1
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c301t⟩
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  decide +kernel
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 135988627
noncomputable def c302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0c0c03d30f40c230f00310000c00f0000f1
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c302t⟩
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  decide +kernel
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 139188627
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc303003800203080ce00f403103c7c000000c0030f0c3d
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 148788627
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f3f00f3003000000c00f000f00
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0c20338c3d00c40f100f4f3d
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 151988627
noncomputable def c305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c3303cc030f0f000000c00f003f00
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033cf40c20338c3d0cc40f100f433d
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c305t⟩
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tl.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 155188627
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7cc030f0f3c3c03f000000c00f000cc0
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c0c203380030cf4f3d03c403d30f4302
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 158388627
noncomputable def c307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xce0c0c03d30f40c230f00310000c00f0000f1
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c307t⟩
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  decide +kernel
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 164788627
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0c0c03d30f40c230f00310000c00f0000f1
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 167988627
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe0c0c03d30f40c230f00310000c00f0000f1
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 180788627
noncomputable def c310tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc0f300f000000c00f003f00
noncomputable def c310tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0cfcf3f0f3cff00c3cf0f3f3c
noncomputable def c310tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4032) c310tll c310tlr
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccfef3f80c23cf7f3d03fbc3d00f4c3d03c7ffc00c43310fc433d
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c310t⟩
theorem c310tll_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tll.values = true := by
  decide +kernel
theorem c310tlr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tlr.values = true := by
  decide +kernel
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4032) c310tll c310tlr (by decide +kernel) c310tll_closed c310tlr_closed
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 183988627
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f100f40313ff3ffc03c7c3c33f3c000000c0030f3cfc
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0c0c3fe33fbcfe3ff80c20f08ffdf0f43fdfff40fe
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 187188627
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f13ff3ffc00c7c3c33f3c000000c0030f3cfc
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0c0fcfe0ff8ffe0f080fe30f7c3d0308cfe
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 132788647
noncomputable def c313tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f3003c300f3f0000000030003c000003c
noncomputable def c313tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c400f1c03c73031000c700310c0c4f031
noncomputable def c313tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208956) c313tll c313tlr
noncomputable def c313trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33b00c230308f03dc00f4303dcc0f400c2
noncomputable def c313trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0cc3030cc0c03033033830cecc33b0303
noncomputable def c313tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c313trl c313trr
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30ccc00), c313t⟩
theorem c313tll_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tll.values = true := by
  decide +kernel
theorem c313tlr_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tlr.values = true := by
  decide +kernel
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208956) c313tll c313tlr (by decide +kernel) c313tll_closed c313tlr_closed
theorem c313trl_closed : every (GhostNGram.checkLocal c313M c313S 2) c313trl.values = true := by
  decide +kernel
theorem c313trr_closed : every (GhostNGram.checkLocal c313M c313S 2) c313trr.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 2) c313tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c313trl c313trr (by decide +kernel) c313trl_closed c313trr_closed
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 2) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 139188647
noncomputable def c314tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3dc00f700f13c0c400f1303c7303c000c7f0000000030000c0f30031
noncomputable def c314tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3303ccc0f03033000c030330c0cc00e0c33b00c2c000800c23030b30ce
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30ccc00), c314t⟩
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 2) c314tl.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 2) c314tr.values = true := by
  decide +kernel
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 2) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 148788647
noncomputable def c315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc7c313cf3c3c0cf3f3cf300f00fc03c000000c000c00c3c
noncomputable def c315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cce0c0c0cefcf40c23338c3df0f7cf103c4cf100f4f3d
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c315t⟩
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tl.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tr.values = true := by
  decide +kernel
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 151988647
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c4331fcf3c3c3cf0031f303f003303c000000c003c00c3c
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cce0c0c0cefcf40c2333bc3d0cf403d03c7cf130f4f3d
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 155188647
noncomputable def c317tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3303cc030f0f000000c00f003f00
noncomputable def c317tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40f1f3c4331fcf0031f0c7f31
noncomputable def c317tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c317tll c317tlr
noncomputable def c317trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e0c080c2003bf3df0f433d3cf4002
noncomputable def c317trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcce000c0ce0c38f0efc38cce
noncomputable def c317tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c317trl c317trr
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c317t⟩
theorem c317tll_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tll.values = true := by
  decide +kernel
theorem c317tlr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tlr.values = true := by
  decide +kernel
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c317tll c317tlr (by decide +kernel) c317tll_closed c317tlr_closed
theorem c317trl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317trl.values = true := by
  decide +kernel
theorem c317trr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317trr.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c317trl c317trr (by decide +kernel) c317trl_closed c317trr_closed
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 164788647
noncomputable def c318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ccfef3f80c230f7c3d03f80f100c7c3130f00003003c00f0f003d
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c318t⟩
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  decide +kernel
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 167988647
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30333fbcfe0308c3df0f40fe03c4031f0c7c000000c0030f003d
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 180788647
noncomputable def c320tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc030f3cc00f00fc03c03f000000c00f000cc0
noncomputable def c320tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc7ffc00c7c31f3f03fc3cf3f3c33f0ffc
noncomputable def c320tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c320tll c320tlr
noncomputable def c320trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3d33f7c3d0cf4f3dffc403d03c7cf10fc4c3d
noncomputable def c320trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c3fe3ffbffe03f8cfe3ff7ffd030bcfe
noncomputable def c320tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c320trl c320trr
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c320t⟩
theorem c320tll_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tll.values = true := by
  decide +kernel
theorem c320tlr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tlr.values = true := by
  decide +kernel
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c320tll c320tlr (by decide +kernel) c320tll_closed c320tlr_closed
theorem c320trl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320trl.values = true := by
  decide +kernel
theorem c320trr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320trr.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c320trl c320trr (by decide +kernel) c320trl_closed c320trr_closed
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 183988647
noncomputable def c321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f43f1f0c40f100f4cfc3ff3c000000c0030f0031
noncomputable def c321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff8303f3f83fe3ff83c203fbffd0ff4ffd0308cfe
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c321t⟩
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tl.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tr.values = true := by
  decide +kernel
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 187188647
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf4c3df0c40f10fc4cfc3ff3c000000c0030f0031
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0c0fcfe0ff8ffe0f080fef3f7ffd0308cfe
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 2689588667
noncomputable def c323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f100f40310000c0030f3031
noncomputable def c323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f3c0cc0f0c3c303030b0c2330b303
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c323t⟩
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tl.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tr.values = true := by
  decide +kernel
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 3969588667
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00b0f100f703d00c70310000c0030f00f1
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3cf03303c30f300c303030b0c2330b303
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 5249588667
noncomputable def c325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00b0f100f703d00c70310000c0030f00f1
noncomputable def c325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3c0c3303c30f0c0f303c308cc2c00cf03
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c325t⟩
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tl.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tr.values = true := by
  decide +kernel
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 7809588667
noncomputable def c326t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c0c2300bc020c0c03103c403c0000c0030f003d
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c326t⟩
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  decide +kernel
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 9089588667
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303fc02030830300c40f10000c0030f003d
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 11649588667
noncomputable def c328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f03080030c0c0f100f4c3c0000c0000c7c02
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c328t⟩
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  decide +kernel
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 16769588667
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffc02030830300c40f10000c0030f003d
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 18049588667
noncomputable def c330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c2330bc0200f703d030b03103c4c3c0000c0000c70f1
noncomputable def c330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33f30ffc3fccfff03330f303f00c3033c0fcc3
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c330t⟩
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tl.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tr.values = true := by
  decide +kernel
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 2689588687
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c30b0f100f703d00c70310000c0030f00f1
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0fcc0cf03f30bc030c0ff03
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 3969588687
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c30b0f100f703d00c70310000c0030f00f1
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0fcc0cf03f30bc030c0ff03
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 1) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 5249588687
noncomputable def c333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc308cc200f703d030b03103c4c3c0000c0000c70f1
noncomputable def c333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3f0c30c3f30f3c0ff03f00c303cc0c0c3
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c333t⟩
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tl.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tr.values = true := by
  decide +kernel
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 7809588687
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbd58000a654000000a995d4753c3a372f56000028100000008a0408b800aacc00113c3a370002800050800000000402ac280001008eae000ab3111d4f0e8dc
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x22e29e1d5e3ab8a7875745ea00018ac0888a78d3b8ea229e34ef57a8053c320000a99900c00001533024474014ef8751d0053be145ea014f0cb57a800060b
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1075133337) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x53c015300a600280010000), (unpackWindows 11 3 5 0x1a8e911d4757022fabd517ac75102237ab00040000), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 2) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1075133337) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 9089588687
noncomputable def c335tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303cccc0330c0cf3003c00000003000cc0033c00
noncomputable def c335tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1f00c7cc31f0cc7333c0f0f33c3c0ccf00031
noncomputable def c335tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208956) c335tll c335tlr
noncomputable def c335trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0c2f30f7c33d0030bc03d033c7ccf1000f40c3d
noncomputable def c335trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc3cfcc30cc3cf3033c00cfc0300c0cf0c3
noncomputable def c335tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64706) c335trl c335trr
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 5 3 2 0xfcc3f00), c335t⟩
theorem c335tll_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tll.values = true := by
  decide +kernel
theorem c335tlr_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tlr.values = true := by
  decide +kernel
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208956) c335tll c335tlr (by decide +kernel) c335tll_closed c335tlr_closed
theorem c335trl_closed : every (GhostNGram.checkLocal c335M c335S 2) c335trl.values = true := by
  decide +kernel
theorem c335trr_closed : every (GhostNGram.checkLocal c335M c335S 2) c335trr.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 2) c335tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64706) c335trl c335trr (by decide +kernel) c335trl_closed c335trr_closed
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 2) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 11649588687
noncomputable def c336tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313cf0031c0c4cc00000c003c00c3c
noncomputable def c336tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30b33d030b03d03c70f100f433d
noncomputable def c336tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c336tll c336tlr
noncomputable def c336trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030c0f3033c0cc03f308003c00fc03
noncomputable def c336trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3fc0f003f00f303c30f
noncomputable def c336tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c336trl c336trr
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c336t⟩
theorem c336tll_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tll.values = true := by
  decide +kernel
theorem c336tlr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tlr.values = true := by
  decide +kernel
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c336tll c336tlr (by decide +kernel) c336tll_closed c336tlr_closed
theorem c336trl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336trl.values = true := by
  decide +kernel
theorem c336trr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336trr.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c336trl c336trr (by decide +kernel) c336trl_closed c336trr_closed
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 15489588687
noncomputable def c337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf703dc3c4cf1f3c4031c0c4c3c0000c00f0f00f1
noncomputable def c337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ffc0c33fccfc303cc0fcc2c308cc2f00cf03
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c337t⟩
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tl.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tr.values = true := by
  decide +kernel
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 16769588687
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c30b0f100f703d00c70310000c0030f00f1
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3fcc0cf03f30bc030c0ff03
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 18049588687
noncomputable def c339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc308cc200f703d030b03103c4c3c0000c0000c70f1
noncomputable def c339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcffcc30cff33f3c0ff03f00c303cc0ccc3
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c339t⟩
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tl.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tr.values = true := by
  decide +kernel
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 20609588687
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333f3c00c030300308003df00f4f0c2f00c40cfc000c730000000030000c0f000f1
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 2) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 24449588687
noncomputable def c341tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c70f1c0c4ffc00c73313cf0fc030f0f000000c003300cfc
noncomputable def c341tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3083c2c30b3fd0308cc2c3f733d03f703dcfc403d0cf43fd
noncomputable def c341tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c341tll c341tlr
noncomputable def c341trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3f30f0c3330c3c3fc0f3033c0fc033f0bfc20c0c0c3
noncomputable def c341trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcffff3f03ff33ff0fc33f3cff0ff
noncomputable def c341tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c341trl c341trr
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c341t⟩
theorem c341tll_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tll.values = true := by
  decide +kernel
theorem c341tlr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tlr.values = true := by
  decide +kernel
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c341tll c341tlr (by decide +kernel) c341tll_closed c341tlr_closed
theorem c341trl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341trl.values = true := by
  decide +kernel
theorem c341trr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341trr.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c341trl c341trr (by decide +kernel) c341trl_closed c341trr_closed
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 18049588787
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc2f3080c200f703dc30b03103c4c3c0000c0000c70f1
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcf3f0cff33ffcfccc3f30cf030c0f303fc0cc3f
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 1537588407
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c303030c03d0000c0000c40c2
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 2817588407
noncomputable def c344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c303030c03d0000c0000c40c2
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c344t⟩
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  decide +kernel
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 4097588407
noncomputable def c345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0030c0c0c300f40020000c0000c40c2
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c345t⟩
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  decide +kernel
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 14337588407
noncomputable def c346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc303030c03d0000c0000c40c2
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c346t⟩
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  decide +kernel
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 15623988407
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c03f03080ce0c0cc3100f7c000000c0000c4c3d
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 15627188407
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0c0c0c303380c2003800330f4c3100f7c000000c0000c4002
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 15630388407
noncomputable def c349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c03f03080ce0c0cc3100f7c000000c0000c4c3d
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c349t⟩
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  decide +kernel
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 15636788407
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x44a20001aa512889fa6a900000029e56516be8fa6800000008a040003f56ca1003347e956000451fab48003227e95600028000508000000004025168000100001027ead22516804fa68
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x89000a8bf0224fd2a2fc004014f91b0224fa3f51800029e64030011a53e46c000014f3020001a53cc09128d1f47b544a20009ed512889f47b50000fd29f94089004fd46
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1179188700841) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xa3f427ea8fa09f47d1fa53c0a7804f7e9400280010000), (unpackWindows 4 3 5 0x22489440040000), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 2) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1179188700841) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 15643188407
noncomputable def c351t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c003f0300c00c20033803030c0f43031000f4f000000003000000c40302
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c351t⟩
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 2) c351t.values = true := by
  decide +kernel
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 15646388407
noncomputable def c352t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c03f03080ce0c0cc3100f7c000000c0000c4c3d
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c352t⟩
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  decide +kernel
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 15655988407
noncomputable def c353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c03f03080fe0c0cc3100f7c000000c0000c4c3d
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c353t⟩
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  decide +kernel
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 15659188407
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00803d30f7c3d00c4c310000c00f003c31
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc0c300fcc3f33fbcfe30fbc3e03f8303
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 15662388407
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c403d30f40310000c00f000c31
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fc30303f8cfef3f80c3
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 15675188407
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd00f4c3d33f40310000c00f000c31
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0f0c03f03fc3030f080fe0ff80c3
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 15678388407
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0ff030c0fe0c0c3c330f4c3100f7c000000c0000c40c2
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 16897588407
noncomputable def c358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0308303030c03d0000c0000c4c02
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c358t⟩
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  decide +kernel
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 22017588447
noncomputable def c359tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1f3c24d0815087cf093420543cf3c24d08150014f0934205414f3c24d08151f3cf093420547e06c00025930581b0000964c3e06c00025931f80d000002000000000000801b58d000002000001400002820000509342054
noncomputable def c359tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x53e00024db413cf8000936d0487e00000933581b5800024cd407e0000093350058000936d040000000293150000134157c8400004d0545010087c000a819000000000850181b580000342487e000000d29
noncomputable def c359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 133298397268) c359tll c359tlr
noncomputable def c359trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1606c00934168f81b0024d05a0087d34153e0487cf4d054f810007d34153e04000000a4c6027cf3d34153e0453cf4d054f813cf3d34153e0400054d054f8101f8000936d04000800a65f710053d34153e0407cf4d054f81
noncomputable def c359trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x934157f0002024d055fc07e00934156f3cf8024d055bdf3e00934156f21f8024d055bc021c0002994f0058024d055bc0000293188030007c00934208021f0024d082000200293706c53e00934156f
noncomputable def c359tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 554269826928730) c359trl c359trr
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 549618377349953) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0xa4c009309340000a000080000), (unpackWindows 21 3 6 0x87e001f81f3e03cf8053e000580021f0007df81b3e06c581b81b5887cf01f3df3cf3cf3c53cf0053c0008000140000), c359t⟩
theorem c359tll_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tll.values = true := by
  decide +kernel
theorem c359tlr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tlr.values = true := by
  decide +kernel
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 133298397268) c359tll c359tlr (by decide +kernel) c359tll_closed c359tlr_closed
theorem c359trl_closed : every (GhostNGram.checkLocal c359M c359S 2) c359trl.values = true := by
  decide +kernel
theorem c359trr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359trr.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 554269826928730) c359trl c359trr (by decide +kernel) c359trl_closed c359trr_closed
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 2) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 549618377349953) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 22017588467
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0c20030b00c2c00f4c0f1000f4c002003c40031c00c4300c000003000cc03300f1
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff003fc030f33030030cc0c330c0c0303c0c0c3003c000cc003cc00c3303
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 2) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 22017588687
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc2c0308003dc03c7c0f1c00f40031c00c4303c000003000cc0f000f1
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc00ff00c33cc0c00c3f030c0303c0c0fc0030000f00033c00fc303
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245954) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 2) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 2) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245954) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part048
