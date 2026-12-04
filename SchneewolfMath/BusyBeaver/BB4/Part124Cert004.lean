import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part124
noncomputable def c431M : Machine 4 := unpackMachine4 767737257
noncomputable def c431tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f343f0100304c0cd0ff30c001000c0300c0cf303301
noncomputable def c431tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc003e03ff800f30cfc8cff2c00c8c0f230fc83ff2
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c431t⟩
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tl.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tr.values = true := by
  decide +kernel
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 2) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 767745257
noncomputable def c432tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30133c043fcc30004cc010c3303ccc000c0300c0f03033cc
noncomputable def c432tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3032c30c8c3cd33f37003233c34c0cd30034cc0d30c34cccd
noncomputable def c432tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c432tll c432tlr
noncomputable def c432trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f20cfcb0cf2333cb03f20fccb00f2c0cc83332c3cc8c0f2
noncomputable def c432trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc0ffe003cc03f3030f800fe33fc83ff2000f80cfe
noncomputable def c432tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200690) c432trl c432trr
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c432t⟩
theorem c432tll_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tll.values = true := by
  decide +kernel
theorem c432tlr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tlr.values = true := by
  decide +kernel
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c432tll c432tlr (by decide +kernel) c432tll_closed c432tlr_closed
theorem c432trl_closed : every (GhostNGram.checkLocal c432M c432S 2) c432trl.values = true := by
  decide +kernel
theorem c432trr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432trr.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 2) c432tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200690) c432trl c432trr (by decide +kernel) c432trl_closed c432trr_closed
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 2) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 767769257
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x97801d374f5d45e0074dd3d0000000031005a5ca000004010157800001005e75a00001d1d79d4474cf7990979d0001da4c45e7400076931d69700000a0c0000000000c01d69d0000030000054000078d000091d33de84
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x979d4cf6516b45e7533d945ac00004cf8490379d6874cf657800150074cf7a00000000d544c055e0001d31275a5c01d33ca8000400000d0e5ca1000001c095784000007026972800074c4800001d33e156
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 535848709838709) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 6 0x74c74cf0001c0000), (unpackWindows 12 3 6 0x1579d45e00979179d25e75e75a75a5c001579d45a5ca000240000), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 2) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 2) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 535848709838709) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 767809257
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc1303f43fcc3000400c10ffc0300c000c033f003fc033cc
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc03fe03ff800f3303c833f203ff4cffdc00c8003e
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 2) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 767825257
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff400c1303f43fcc000c0300c0cf30c001
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcc0ffe003cc3ff2c00c8c0f20cfc8003e
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 2) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 765505277
noncomputable def c436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f300cc0f33c08302cc0803ec3370c10334c0c00c0c300307002
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c436t⟩
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  decide +kernel
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 765569277
noncomputable def c437tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf330c0cf030ccccfc0ff000c0c300fc3ff0
noncomputable def c437tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f73c13f07fc103070c1cf30fccff303c1
noncomputable def c437tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c437tll c437tlr
noncomputable def c437trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffb03e03fb0fefff70020ff73fd3ff403e
noncomputable def c437trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcccf300cc0f3c3cfcf3
noncomputable def c437tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c437trl c437trr
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c437t⟩
theorem c437tll_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tll.values = true := by
  decide +kernel
theorem c437tlr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tlr.values = true := by
  decide +kernel
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c437tll c437tlr (by decide +kernel) c437tll_closed c437tlr_closed
theorem c437trl_closed : every (GhostNGram.checkLocal c437M c437S 1) c437trl.values = true := by
  decide +kernel
theorem c437trr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437trr.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 1) c437tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c437trl c437trr (by decide +kernel) c437trl_closed c437trr_closed
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 765577277
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd3f043c1cf07fc10304cccf330c0c00c0c30f0330c1
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f333cfcf3cfcc03303cc0fe00fb03ec3fb0f3
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 765593277
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fdc0080c1c3040fdf030ccc00c0c303033ccc
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c3cccf3c0f803303cfcf3
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 765825277
noncomputable def c440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf80f3c308302cc0803e0334f0c0304f3000c0c303033002
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c440t⟩
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  decide +kernel
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 765833277
noncomputable def c441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc0f30f3700200f8c0c0304cf000c0c303fc00cd
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c441t⟩
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  decide +kernel
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 765905277
noncomputable def c442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc03e0cf83c2cc0b0c2cf080fd3c300c13cc003030c03303033002
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c442t⟩
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  decide +kernel
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 766081277
noncomputable def c443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf3300803e03040303033002
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c443t⟩
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  decide +kernel
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 766305277
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3030f0c0307cf000c3c30fcc3ff0
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30cf8c333ccf3c2c00b302c30803e
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 766705277
noncomputable def c445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40c1c3040fdf030ccc00c0c303033ccc
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf3ffc803e0fcb3f23fcb03e
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c445t⟩
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tl.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 766713277
noncomputable def c446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40c1c3040fdf030ccc00c0c303033ccc
noncomputable def c446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3c3cccf300fb03e03cfcf3
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c446t⟩
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tl.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tr.values = true := by
  decide +kernel
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 767097277
noncomputable def c447tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c37c30d3f00400c100c340c010f004300c000c0f0303c0333c01
noncomputable def c447tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f3cc3cc003ecc0cc00f300cc8c332cc334c032f00cbc332
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c447t⟩
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tl.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tr.values = true := by
  decide +kernel
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 2) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 767169277
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd0304fccff330c10f30cccf330c0c00c3c30f0333cc
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f333cfcf3cfccc3303cc0fe00fb03ec3fb0f3
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 767177277
noncomputable def c449tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f330fccff33c0c00c3c303030ccc
noncomputable def c449tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff7cfd0ff7fc10f073c13f04cfd
noncomputable def c449tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c449tll c449tlr
noncomputable def c449trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffb0fe0ffb03efff703200f80fe
noncomputable def c449trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcfcf303cf0f333cc3f3
noncomputable def c449tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c449trl c449trr
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c449t⟩
theorem c449tll_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tll.values = true := by
  decide +kernel
theorem c449tlr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tlr.values = true := by
  decide +kernel
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c449tll c449tlr (by decide +kernel) c449tll_closed c449tlr_closed
theorem c449trl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449trl.values = true := by
  decide +kernel
theorem c449trr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449trr.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c449trl c449trr (by decide +kernel) c449trl_closed c449trr_closed
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 767185277
noncomputable def c450tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf33f0cc0cf33f00c000c0f0300c030f0cc
noncomputable def c450tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f8003ef00f8c0320030430fdcc3f7c032
noncomputable def c450tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c450tll c450tlr
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffcf3ff33ffcc0ff33cfcff3f30ffcc33f33c3cff0f3cc0cc03fe30ffbc3fe003cf33f3
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c450t⟩
theorem c450tll_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tll.values = true := by
  decide +kernel
theorem c450tlr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tlr.values = true := by
  decide +kernel
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c450tll c450tlr (by decide +kernel) c450tll_closed c450tlr_closed
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 2) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 767425277
noncomputable def c451tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0c3ffc0300c3c0300cf0000c030f03c3c03ff0
noncomputable def c451tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3433cd03f3403c10c3303ccc0030403cd
noncomputable def c451tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65292) c451tll c451tlr
noncomputable def c451trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fbcff2000fbc3f2f00c80f3230fc8cff2
noncomputable def c451trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc0cf30f3cc00f333cf800fe033f830f3
noncomputable def c451tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3902) c451trl c451trr
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c451t⟩
theorem c451tll_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tll.values = true := by
  decide +kernel
theorem c451tlr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tlr.values = true := by
  decide +kernel
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65292) c451tll c451tlr (by decide +kernel) c451tll_closed c451tlr_closed
theorem c451trl_closed : every (GhostNGram.checkLocal c451M c451S 2) c451trl.values = true := by
  decide +kernel
theorem c451trr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451trr.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3902) c451trl c451trr (by decide +kernel) c451trl_closed c451trr_closed
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 2) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 767433277
noncomputable def c452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf03200f833330300c100c0cf03fc03cd
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c452t⟩
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  decide +kernel
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 8447681277
noncomputable def c453tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f33f0c3333cccf03030c00c03303030f0c
noncomputable def c453tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f233cbcf20fc80f20307032cccb0f2
noncomputable def c453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c453tll c453tlr
noncomputable def c453trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffec3f83fecff833effc803ec0fb33e
noncomputable def c453trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcfffcc3cf3f3c3f303cccf3f3ccff3
noncomputable def c453tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c453trl c453trr
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c453t⟩
theorem c453tll_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tll.values = true := by
  decide +kernel
theorem c453tlr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tlr.values = true := by
  decide +kernel
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c453tll c453tlr (by decide +kernel) c453tll_closed c453tlr_closed
theorem c453trl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453trl.values = true := by
  decide +kernel
theorem c453trr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453trr.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c453trl c453trr (by decide +kernel) c453trl_closed c453trr_closed
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 21247681277
noncomputable def c454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3e33cbcf20f07fcc03070320f30cccf330c0c00c03f0f030fcc
noncomputable def c454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff3fcfcf30fcfff303ccffefff83fe03fb0fecff8cf3
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c454t⟩
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tl.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tr.values = true := by
  decide +kernel
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 766097297
noncomputable def c455tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x4de0000e0257a02801906145e80a00000401000000003100537a000000a0d25e7464145d40979d690517500000000000c013789000003000004c000078d0000951439e8c
noncomputable def c455tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x4de80019050a9e80a0001901200001450e8c9897a00064142a00979051781d60284000006027a029a690614497a019050a5d25e81a4142974000400000d0e
noncomputable def c455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 536605054212177) c455tll c455tlr
noncomputable def c455trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x7a028669a418a029869a69a4200001450e8d39e80a0066906280a600006690a029800669a424de80669050a897a069a4142a4de81a69050aa029819a69a42
noncomputable def c455trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x979051474ec04de000009030000143a3240c0000000353130137864145208025e6905148200025051439e8001341450e7a009786414520804de69051482
noncomputable def c455tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 536606396551266) c455trl c455trr
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 166713880745002) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x69a68669a00669051469050641469a40669000641450e000180000), (unpackWindows 8 3 6 0x4de8097a001378025e0004de80a000240000), c455t⟩
theorem c455tll_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tll.values = true := by
  decide +kernel
theorem c455tlr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tlr.values = true := by
  decide +kernel
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 536605054212177) c455tll c455tlr (by decide +kernel) c455tll_closed c455tlr_closed
theorem c455trl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455trl.values = true := by
  decide +kernel
theorem c455trr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455trr.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 536606396551266) c455trl c455trr (by decide +kernel) c455trl_closed c455trr_closed
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 2) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 166713880745002) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 764849297
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x307300c0cc33330c0ccc33330000c3303000cc0300c
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333cc00f3303cc0cf3000f8033e303340ccd33334c033
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 2) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 765017297
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1cc04f010304c0c00c0c300030301
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf03303cc03ec3340c2c308033
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 765177297
noncomputable def c458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3073013c040c1000700100c0c303030301
noncomputable def c458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300fb03303cc0c203370cd000b0c2
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c458t⟩
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tl.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tr.values = true := by
  decide +kernel
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 765337297
noncomputable def c459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cf0c2c3340c200fb0c13c040c10c0403030c0c0ccc040cd
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c459t⟩
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  decide +kernel
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 765817297
noncomputable def c460tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3040cc10cc07330c00c073301cc03333300c0300330000c330300ccc0330c
noncomputable def c460tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3333cc00f300cf8c033303cc0cc23330800c203334cccd30308003e
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c460t⟩
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tl.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 2) c460tr.values = true := by
  decide +kernel
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 2) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 766137297
noncomputable def c461tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0cd0fc0400c10f0333ff00c0303301cf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c461tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf330ccccf33300cc003e030f8cc3330f08c0c233308330230f34cfcd0fc08cfc2
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c461t⟩
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tl.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tr.values = true := by
  decide +kernel
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 2) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 766617297
noncomputable def c462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cf0f2c3340f200fb0c13c040c10c0403030c0c0ccc040cd
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c462t⟩
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  decide +kernel
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 766777297
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30400dcc04f0103070013004c0c00c0c300004301
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cf0f200fb03300cb03230340cdc3340f2
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 765185297
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f300fb3023c0b033c3370c10334c0c00c0c300304302
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 765345297
noncomputable def c465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cf0c23c080c200f830203370cd030403030c0c0cc307302
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c465t⟩
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  decide +kernel
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 765505297
noncomputable def c466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f300fb3023c0b033c3370c10334c0c00c0c300304302
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c466t⟩
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  decide +kernel
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 765825297
noncomputable def c467tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf0cfcc030f0cc3c33c30000c33030030c33330
noncomputable def c467tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3040c0c0f0333ff00cfc333f00ffc0300c
noncomputable def c467tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c467tll c467tlr
noncomputable def c467trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc08330203c080fcd3333403cd30f34cfcd
noncomputable def c467trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc0f3333ccc0333030f8c033330ccc333
noncomputable def c467tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c467trl c467trr
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c467t⟩
theorem c467tll_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tll.values = true := by
  decide +kernel
theorem c467tlr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tlr.values = true := by
  decide +kernel
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c467tll c467tlr (by decide +kernel) c467tll_closed c467tlr_closed
theorem c467trl_closed : every (GhostNGram.checkLocal c467M c467S 2) c467trl.values = true := by
  decide +kernel
theorem c467trr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467trr.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 2) c467tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c467trl c467trr (by decide +kernel) c467trl_closed c467trr_closed
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 2) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 765985297
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3040c0d0f0333ff00c0300001cf3c33f30cc3c33c30000c33030cccc333f0
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33ccc00f3330cc0c3e300ccc3330fc080c020cc08cfcd33334c3cd00008003e
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 2) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 766145297
noncomputable def c469tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03000c1ccfc33ff00c0333f30cc3c33c30000c33030cccc33cf0
noncomputable def c469tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ccc00f3300cccc3330ccc3f02000f8cfcd33334c3cd0cc080c3e
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c469t⟩
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tl.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tr.values = true := by
  decide +kernel
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 2) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 766785297
noncomputable def c470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc334cc1f3040cdf0300c100c0c3030330c1
noncomputable def c470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cc0f3c3cccf300fb03eccc8f32fccb033
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c470t⟩
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tl.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tr.values = true := by
  decide +kernel
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 767105297
noncomputable def c471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332c3040cdc337c0c00c0c3030300c1
noncomputable def c471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf0f333cf0333ccbf3200f80f3
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c471t⟩
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tl.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tr.values = true := by
  decide +kernel
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 767585297
noncomputable def c472tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333400c103304c0cdcc030330c000c330300c033330c
noncomputable def c472tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333cc00f3303cc0cf3000f8033e00cc83332cccc8c033
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c472t⟩
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tl.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 2) c472tr.values = true := by
  decide +kernel
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 2) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 767457297
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f40c1c304c3df3c0c0c00c0c3033c3c01
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3c3cf03200fb033cff4ffd33f7cfd0ff7ffd
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 11004913297
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303ccf3f3cc0f3c0fb033c3cf0fdc3040fdf03003030c0c0c030403e
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 4604929297
noncomputable def c475tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xac2b35ce09000680735c0ac2a01ce090006cd738246c2b35ce0900068000824ac2a0002092b03800018000000000601b038000180000135cc601b0a8073824
noncomputable def c475tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2e6b9b5036039ae7540d8000399d8560000e6740000e6b9b5ac2b35cd7000000003201ac2a01cd700006cd735c06c2b35cd7000002e63201
noncomputable def c475tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1858244916672) c475tll c475tlr
noncomputable def c475trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xd8000038385600000e0eb0700734ae6c1d35cd2bab074d734aeac1c00012380024d7348e0360b9ae7561582e6b9d500080001239b0700734ae
noncomputable def c475trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xd82e6b74f8560b9add3e158000374f036039add3e1580e6b74f856039a6aec0d82e69abb0000b9a5a4e1580009abb036039a6aee1582e69abb
noncomputable def c475tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38547) c475trl c475trr
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2291380173269) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26b980735cd639ac0018000), (unpackWindows 6 3 5 0x2b0ab615856006c00068000), c475t⟩
theorem c475tll_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tll.values = true := by
  decide +kernel
theorem c475tlr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tlr.values = true := by
  decide +kernel
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1858244916672) c475tll c475tlr (by decide +kernel) c475tll_closed c475tlr_closed
theorem c475trl_closed : every (GhostNGram.checkLocal c475M c475S 2) c475trl.values = true := by
  decide +kernel
theorem c475trr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475trr.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38547) c475trl c475trr (by decide +kernel) c475trl_closed c475trr_closed
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 2) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2291380173269) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 17404929297
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff4003e003040fc1303f4300c0cf3033f0000c3303003fc03fcc
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffc00f303fccc0ff03ffb3ffecc3f803feccff8c033
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208958) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 2) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208958) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 765265297
noncomputable def c477t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf0f300fb3c23f0b033c3f70c103f4c0c00c0c3003043c2
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c477t⟩
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  decide +kernel
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 766065297
noncomputable def c478t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc033003cc33c2003080cc2000f800c103cf4300c000c3303000c04c0fd
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c478t⟩
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 2) c478t.values = true := by
  decide +kernel
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 767097357
noncomputable def c479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30400dff33f0cf330001f033ff03033f3000c3c30f3c0f0c
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf33fccf330cf8c3303cc0320cc8ccd0c34f0d3f3403e
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c479t⟩
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tl.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 767105357
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304c0c3c33cf000c3c30fcc3ff0
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc333ccc03e3334fcd00c833e
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 1) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 766177357
noncomputable def c481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3c008c0200f80c100c0c0c300403d
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c481t⟩
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  decide +kernel
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 8444913357
noncomputable def c482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c03e30cc0f3030403d00c3c303030cfd
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c482t⟩
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  decide +kernel
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 21244913357
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d0cf40c100f4c3df030ccc00c3c303033ccc
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc0f333cfcf300f8c33fcf4cfdf3f7c33
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 16126081397
noncomputable def c484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f300803e03cc0c100c0c0c3007002
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c484t⟩
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  decide +kernel
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 18684865397
noncomputable def c485t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf3303cc33e3f3403e30cc0c13030f0cf3c0030f0c3f30ffc0ccd
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c485t⟩
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  decide +kernel
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 18684945397
noncomputable def c486tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff33ccc3f33c0c00c3c303030ccc
noncomputable def c486tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfffe30cc3fe33f7cfd00f8ffe
noncomputable def c486tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c486tll c486tlr
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff3cfff3ff3ffc3f00fcc3f3fcccf3f3cc3f3ffcc33f
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c486t⟩
theorem c486tll_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tll.values = true := by
  decide +kernel
theorem c486tlr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tlr.values = true := by
  decide +kernel
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c486tll c486tlr (by decide +kernel) c486tll_closed c486tlr_closed
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 766097437
noncomputable def c487tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x12e500d0c514b946d431466e500002010000000c804137000050d027a6852f4009eea14bd00000000060013e800018000260003ad0004c294efc
noncomputable def c487tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x25c03428a92e500068129b94001a0480004294fa600130a5ddd5ca20000302025c68515740976a1455d0026000ddd4002000068e
noncomputable def c487tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1298534829137) c487tll c487tlr
noncomputable def c487trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x72b0036b508004ea14a3a0027a8528e9cac0006d4204ddad428a80049a14a3a025c6d428a81371b50a2a025dad428a80099a14a3a
noncomputable def c487trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3664d2e56b5a8629b95ad6a188000529f4839b94036a1892e51b5a86272b1ad6b5080004294fce4b94036a18a6e51b5a862
noncomputable def c487tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1970344930626) c487trl c487trr
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 83484281386) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1ad68dad00da8529a850d0a6b5036a003400030000), (unpackWindows 7 3 5 0x4c137012e9b9497280048000), c487t⟩
theorem c487tll_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tll.values = true := by
  decide +kernel
theorem c487tlr_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tlr.values = true := by
  decide +kernel
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1298534829137) c487tll c487tlr (by decide +kernel) c487tll_closed c487tlr_closed
theorem c487trl_closed : every (GhostNGram.checkLocal c487M c487S 2) c487trl.values = true := by
  decide +kernel
theorem c487trr_closed : every (GhostNGram.checkLocal c487M c487S 2) c487trr.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1970344930626) c487trl c487trr (by decide +kernel) c487trl_closed c487trr_closed
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 2) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 83484281386) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 765497437
noncomputable def c488t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc30cd00c08003e0300400c1000c0f0300c0f0030d
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c488t⟩
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 2) c488t.values = true := by
  decide +kernel
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 766137437
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x4c3c3cf3cf000c3c30fcc3ff0
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc03e0cf80020c34ccd3f34302
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 767097437
noncomputable def c490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03400d3034001f3f3ffc0304f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff303cccf330cc03e0cf8f3300c8fcdff34ccd3c37f0df334332
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c490t⟩
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tl.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tr.values = true := by
  decide +kernel
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 767737437
noncomputable def c491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc130f0f3c0007cf000c3c30fcc3ff0
noncomputable def c491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30fc803e0cf83323334fcd00c80f2
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c491t⟩
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tl.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tr.values = true := by
  decide +kernel
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 764865437
noncomputable def c492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33e03ccfcd0304ccd00fbff030f3f3000c3c30f3c0f3c
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c492t⟩
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  decide +kernel
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 3324873437
noncomputable def c493t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c03e03cc0c100c3c3030f0ccd
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c493t⟩
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  decide +kernel
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 16124873437
noncomputable def c494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334cc1f307c3c00c3c3030f00c1
noncomputable def c494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccf300fb03e03cfcf3
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c494t⟩
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tl.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tr.values = true := by
  decide +kernel
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 11004905437
noncomputable def c495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30f0f3c0307cf000c3c30fcc3ff0
noncomputable def c495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffff80f3333ff3e00fbc3e0cfbcfe
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c495t⟩
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tl.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tr.values = true := by
  decide +kernel
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 23804905437
noncomputable def c496tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3d7204cead335c8133ab4cd72f6bead0f5ccdafab4cd7336bead0f5c8000aa4cd720002a92b9a80001800000000060011a800018000220002a90f5cbdafab4
noncomputable def c496tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x880035d53d72000d754003cdafadc000e04ceb70000000320101ea0027332b9a8009cccae6ad7b72f007aa66dcbcae6a99b72f0003bdafadc
noncomputable def c496tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32939891900) c496tll c496tlr
noncomputable def c496trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1ea04cdb9ab9a81336e6ae6af6bdb9807acdaf6e6ae6b36bdb980004dafb9e000004cef1ab95800048e00080001238115800048e0000f6bee7807abdaf6e6
noncomputable def c496trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf5ca66d7d7cd7299b5f5cf5cb5ed7d7cd72d7b5f5c003a66d7d73d7200266bf35c80099af000099dce0c0000009893002200266bc003b5ed7d7
noncomputable def c496tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56587139) c496trl c496trr
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3529523606997) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x4ce6d7bdaf4cdad7b40048000), (unpackWindows 7 3 5 0x19ae4f5cd73501ea00440038000), c496t⟩
theorem c496tll_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tll.values = true := by
  decide +kernel
theorem c496tlr_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tlr.values = true := by
  decide +kernel
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32939891900) c496tll c496tlr (by decide +kernel) c496tll_closed c496tlr_closed
theorem c496trl_closed : every (GhostNGram.checkLocal c496M c496S 2) c496trl.values = true := by
  decide +kernel
theorem c496trr_closed : every (GhostNGram.checkLocal c496M c496S 2) c496trr.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56587139) c496trl c496trr (by decide +kernel) c496trl_closed c496trr_closed
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 2) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3529523606997) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 2044945437
noncomputable def c497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd03070c13ff03fccff3ffc33f00fcc3f0c3c00c3c30f0f3cfc
noncomputable def c497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfffcf3f33fcc3cfc3cfffe03cf3fe00f83fe3ff83f3
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c497t⟩
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tl.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tr.values = true := by
  decide +kernel
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 4604945437
noncomputable def c498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f403efff00c133f4cfcf3f0c3c00c3c30f0f0ffc
noncomputable def c498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf3fcfff30f3fffe03cf3fec3f83fe3ff83f3
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c498t⟩
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tl.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tr.values = true := by
  decide +kernel
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 14844945437
noncomputable def c499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ffcfff00c1f0f0cfc00c3c3030f3cfc
noncomputable def c499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3fffffe00f83fe3ff80f3
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c499t⟩
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tl.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tr.values = true := by
  decide +kernel
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 16124945437
noncomputable def c500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4ffcfff00c1f0f0cfc00c3c3030f3cfc
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcfff3ffbffefff403e0ff80f3
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c500t⟩
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tl.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 17404945437
noncomputable def c501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4ffcfff00c1f0f0cfc00c3c3030f3cfc
noncomputable def c501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3f30ffcfff3ffbffe33fbcfe0ff80f3
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c501t⟩
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tl.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tr.values = true := by
  decide +kernel
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 18684945437
noncomputable def c502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f403efff00c133f4cfcf3f0c3c00c3c30f0f0ffc
noncomputable def c502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff03cc3f33ffbffef0cfc3f
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c502t⟩
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tl.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tr.values = true := by
  decide +kernel
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 21244945437
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3043c10ff0ffcfff3c3c33f03f000c3c3030f3cfc
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc0f30fcc3ff0ff8ffef3f403e03fbffe
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 23804945437
noncomputable def c504tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x377d806dbbc3df6d7c6ef007b8003ab4beee000ead0f7d806dbbc3dea000123377a800048c00000000602f54800018004ee00006000098000bac
noncomputable def c504tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc804003806dbe4000ed7c6f90003c5f1be4beee36bf71007bbe2fdc43df717c6ef377dc5f1bbc01ee36bf712fbbbe2fdc4
noncomputable def c504tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3813316434876) c504tll c504tlr
noncomputable def c504trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbeeed7c5fb807b806d7d6beee01b5f5807bb5f17ee0000d7c727800045f1c9eddea000da9400980036dd00080001638000006dcce
noncomputable def c504trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xddf6f8be37f77d8daf8df000ef8be37cf7dbe2f8df0000002e64c0038daf8dfbeef17c5fb80000db93830000f8e4e0cf7d8daf8df
noncomputable def c504tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33225119726) c504trl c504trr
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1063675508389) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x117c5af8be2f1b5e01b40018000), (unpackWindows 9 3 5 0x6efb3df77ddc07beef53dea004c0038000), c504t⟩
theorem c504tll_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tll.values = true := by
  decide +kernel
theorem c504tlr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tlr.values = true := by
  decide +kernel
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3813316434876) c504tll c504tlr (by decide +kernel) c504tll_closed c504tlr_closed
theorem c504trl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504trl.values = true := by
  decide +kernel
theorem c504trr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504trr.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33225119726) c504trl c504trr (by decide +kernel) c504trl_closed c504trr_closed
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 2) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1063675508389) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 25084945437
noncomputable def c505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4ffcfff00c1f0f0cfc00c3c3030f3cfc
noncomputable def c505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3fffffe00f83fe3ff80f3
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c505t⟩
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tl.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tr.values = true := by
  decide +kernel
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 765489457
noncomputable def c506tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333c0c0f3f03c0ccf30330000c0303000cc3c330
noncomputable def c506tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccc1fc3040cc1c330700c13c007f00100304f0c1
noncomputable def c506tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258876) c506tll c506tlr
noncomputable def c506trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33ef00f8033ec0cfbc002ff30400cdc0334003e
noncomputable def c506trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf3c33cfccf33f3cff0f3003cf00f33c3cc0cf3
noncomputable def c506tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c506trl c506trr
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fcc00), c506t⟩
theorem c506tll_closed : every (GhostNGram.checkLocal c506M c506S 2) c506tll.values = true := by
  decide +kernel
theorem c506tlr_closed : every (GhostNGram.checkLocal c506M c506S 2) c506tlr.values = true := by
  decide +kernel
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 2) c506tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258876) c506tll c506tlr (by decide +kernel) c506tll_closed c506tlr_closed
theorem c506trl_closed : every (GhostNGram.checkLocal c506M c506S 2) c506trl.values = true := by
  decide +kernel
theorem c506trr_closed : every (GhostNGram.checkLocal c506M c506S 2) c506trr.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 2) c506tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c506trl c506trr (by decide +kernel) c506trl_closed c506trr_closed
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 2) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 765505457
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370c10337c0100c0c3030f00c1
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc03303cff020c0b3023c0803e
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 765569457
noncomputable def c508tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c3c33f3cfccfc0ff000c0c300fc3ff0
noncomputable def c508tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f73c13f07fc103070c13ff3ffcf0043c1
noncomputable def c508tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c508tll c508tlr
noncomputable def c508trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbffdc00803e0ff73fdc3f4cfdf3f4ffd
noncomputable def c508trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fcf3f33fcc0f30ffb3fe00cf0f3
noncomputable def c508tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c508trl c508trr
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c508t⟩
theorem c508tll_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tll.values = true := by
  decide +kernel
theorem c508tlr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tlr.values = true := by
  decide +kernel
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c508tll c508tlr (by decide +kernel) c508tll_closed c508tlr_closed
theorem c508trl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508trl.values = true := by
  decide +kernel
theorem c508trr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508trr.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c508trl c508trr (by decide +kernel) c508trl_closed c508trr_closed
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 765577457
noncomputable def c509tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13ff3ffcf004cfc00c0c3030f3cfc
noncomputable def c509tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40fdc3f7fc10f073c13f07c3d
noncomputable def c509tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c509tll c509tlr
noncomputable def c509trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f803e03fbffd0ff73fd3ff7002
noncomputable def c509trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcf3f33fcf0f3cff803303cc3f3
noncomputable def c509tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c509trl c509trr
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c509t⟩
theorem c509tll_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tll.values = true := by
  decide +kernel
theorem c509tlr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tlr.values = true := by
  decide +kernel
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c509tll c509tlr (by decide +kernel) c509tll_closed c509tlr_closed
theorem c509trl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509trl.values = true := by
  decide +kernel
theorem c509trr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509trr.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c509trl c509trr (by decide +kernel) c509trl_closed c509trr_closed
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 8446081457
noncomputable def c510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c02c008c023307f010307cc1fcf033c3cf0c3c00c0330f0f3c01
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf33cf33e03cfcf3f0fb03e30fb0c23c0bf0200f833e
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c510t⟩
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tl.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 9726081457
noncomputable def c511tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0080c02003040002f0008fc0100c043c3c000c0303c3c004f301
noncomputable def c511tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc00cf0c0f80c3e0f0f800c2f030bc3023f00803023cc08003e
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248834) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c511t⟩
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tl.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 2) c511tr.values = true := by
  decide +kernel
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 2) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248834) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 11006081457
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c08302cc08c02000b002f0080c1f007f013cf003030f3c3cfcf3cc1
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf33cff3e03cfcf3ccfbc3e0cfb03ec30803e30f8f3e
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 23806081457
noncomputable def c513tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300bcc020000bc0023c008fc013fc043c3c000c0303c3c00400c1
noncomputable def c513tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3003fc303e030f83c3e00f0bc3c203c0bcf023fc08003e
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64514) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0xf0c0), c513t⟩
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 2) c513tl.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 2) c513tr.values = true := by
  decide +kernel
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 2) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64514) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 767089457
noncomputable def c514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c304f3cfcf3c01f0f033c00c3c3030f333c
noncomputable def c514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccc3303cf0f3c0c803ef304ccdf33703e
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c514t⟩
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tl.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 1) c514tr.values = true := by
  decide +kernel
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 767097457
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc100c340c013f007fc013c0f0f001000c0f0300c0f3f001
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3cf3033003cc30f300ccbc3320c33730cdf00c8003e
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 2) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 767105457
noncomputable def c516tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc30430cdfc00400c13c304333cfccf0303c000c0f030fc0f0f001
noncomputable def c516tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3cffcf33c3cff0f3033cfc33ecc0cfc03ef00c8003e00cf800f3
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c516t⟩
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tl.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 2) c516tr.values = true := by
  decide +kernel
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 2) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 767169457
noncomputable def c517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf004ffcfff03fc00c3c3030f33fc
noncomputable def c517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccc3303cf032c304cfdf3f403e
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c517t⟩
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tl.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tr.values = true := by
  decide +kernel
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 767177457
noncomputable def c518tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf004ffcfff0cfc00c3c3030f3cfc
noncomputable def c518tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f4fc1c3043c1cf07fc1
noncomputable def c518tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c518tll c518tlr
noncomputable def c518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf0f330cc0f30fcc3fe03fb0fec0cb3fd3ff7ffd00fb3fe
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c518t⟩
theorem c518tll_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tll.values = true := by
  decide +kernel
theorem c518tlr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tlr.values = true := by
  decide +kernel
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c518tll c518tlr (by decide +kernel) c518tll_closed c518tlr_closed
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tr.values = true := by
  decide +kernel
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 9727681457
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf303f3c003e00fc80ff20cff800c1f00c8f001000c0303c03c04f0f2
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 2) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 11007681457
noncomputable def c520t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc0fcf000f803f203fc833fe3c3cbc03203cc8f001000c0303c003040cf2
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c520t⟩
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 2) c520t.values = true := by
  decide +kernel
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 17407681457
noncomputable def c521t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc003e0cff800f300307c032000c0303c3c004f0f2
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c521t⟩
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 2) c521t.values = true := by
  decide +kernel
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 23807681457
noncomputable def c522t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf303ffc0ff2000f833fe00307c032000c0303c3c004f0f2
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c522t⟩
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 2) c522t.values = true := by
  decide +kernel
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 765505477
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf03303cff02cc08f0200fbc0203370cd030403030c0c3cc304302
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 765969477
noncomputable def c524t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccc02f00803e030400d00c003c30f0c0d
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c524t⟩
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  decide +kernel
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 765985477
noncomputable def c525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf3f00803e030403030f0c0d
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c525t⟩
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  decide +kernel
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 8446081477
noncomputable def c526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0cf0cf803e30f8f3efc080c1f008c3c00c03303cf3cc2
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c526t⟩
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  decide +kernel
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 9726081477
noncomputable def c527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc08002f00830100c0c3c3cf00c1
noncomputable def c527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3e03ccc3e030bcc200f833e
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c527t⟩
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tl.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tr.values = true := by
  decide +kernel
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 21246081477
noncomputable def c528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e0f07c0200f83fc3ff0c3c00c03f033f00c1
noncomputable def c528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffc3f303fccff3ffbffe33fbcfe0ff80f3
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c528t⟩
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tl.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tr.values = true := by
  decide +kernel
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 8446241477
noncomputable def c529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e03cc00f0304c0200c003c30f3c02
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c529t⟩
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  decide +kernel
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 11006241477
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f00f80f3030403030f3c02
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 21246241477
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0fbc0203043c100f8cfc0ff0c3c00c03f003f0ffc
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfff30fc0ff33ffffe03cc3fe33fbcfe3ff83f3
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 23806241477
noncomputable def c532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbc0200f8ffc00c0c3c33f00c1
noncomputable def c532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc0f3f3f83fefff83f3
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c532t⟩
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tl.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tr.values = true := by
  decide +kernel
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 766609477
noncomputable def c533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f3c803ef0c8ccdf334cf2fcf033c3cf0c3c00c3c30f0f00c1
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c533t⟩
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  decide +kernel
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part124
