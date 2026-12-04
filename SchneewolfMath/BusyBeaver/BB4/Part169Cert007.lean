import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c429M : Machine 4 := unpackMachine4 1098773597
noncomputable def c429tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc43031330c43c31000f00c3c000c0303000cc0c031
noncomputable def c429tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300020f034330d00334300d033c403f130034cc0d
noncomputable def c429tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c429tll c429tlr
noncomputable def c429trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333023f00b030230c08cc02cc008f002c300b3c02
noncomputable def c429trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30f038330e0c338300e30308f0c230038cc0e
noncomputable def c429tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62210) c429trl c429trr
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c429t⟩
theorem c429tll_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tll.values = true := by
  decide +kernel
theorem c429tlr_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tlr.values = true := by
  decide +kernel
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c429tll c429tlr (by decide +kernel) c429tll_closed c429tlr_closed
theorem c429trl_closed : every (GhostNGram.checkLocal c429M c429S 2) c429trl.values = true := by
  decide +kernel
theorem c429trr_closed : every (GhostNGram.checkLocal c429M c429S 2) c429trr.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 2) c429tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62210) c429trl c429trr (by decide +kernel) c429trl_closed c429trr_closed
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 2) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 1162773597
noncomputable def c430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3002f008c0d0c34f0d0cc4f3100c003c30c40f1
noncomputable def c430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0e03ccfc2ff08c0ef3083c2fc0b0c2330b3c2
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c430t⟩
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tl.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 1) c430tr.values = true := by
  decide +kernel
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 1226773597
noncomputable def c431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc0230380f303c4c0d00c003c30c7002
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c431t⟩
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  decide +kernel
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 1290797217
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc023038c0d00c0c3103c7002
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 2954797217
noncomputable def c433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f300bc02303800d3034c3100c003103c7002
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c433t⟩
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  decide +kernel
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 4234797217
noncomputable def c434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003fc02c008c02303800d3034c3100c003103c4002
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c434t⟩
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  decide +kernel
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 5514797217
noncomputable def c435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff008c0e000cc0d00c0c3103c7002
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c435t⟩
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  decide +kernel
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 5834797217
noncomputable def c436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf00cc333f0083cdc008c0e3034c3103c4cf000c0c303fc00cd
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c436t⟩
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  decide +kernel
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 7690797217
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc023038c0d00c0c3103c7002
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 9354797217
noncomputable def c438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00f300bc02303800d3034c3100c003103c7002
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c438t⟩
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  decide +kernel
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 10634797217
noncomputable def c439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003fc02c008c02303800d3034c3100c003103c4002
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c439t⟩
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  decide +kernel
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 11914797217
noncomputable def c440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff008c0e000cc0d00c0c3103c7002
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c440t⟩
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  decide +kernel
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 14346797217
noncomputable def c441t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c03ff008c0e0c0cc0d0334c3100c0c3003c7002
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c441t⟩
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  decide +kernel
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 14474797217
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c4c0d3c34c3100c0c303cc0f31
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3038f0e0c0f0c2f00b302fc0bcc2
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 15306797217
noncomputable def c443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3002f008c0d3c340cd30c4f3100c0c303cc00f1
noncomputable def c443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f300fcf0e0ccc0f3cf0bfc2fc0b0c2f308c0e
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c443t⟩
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tl.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tr.values = true := by
  decide +kernel
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 15370797217
noncomputable def c444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc023038c0d00c0c3103c7002
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c444t⟩
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  decide +kernel
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 17034797217
noncomputable def c445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fcc02f008c0e0034c0d00c0c3103c7002
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c445t⟩
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  decide +kernel
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 20618797217
noncomputable def c446tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03403f1300343031000c000f0300c400f1
noncomputable def c446tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc30ce0c00cc00e3000b30023c008300e
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c446t⟩
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tl.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 2) c446tr.values = true := by
  decide +kernel
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 2) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 20682797217
noncomputable def c447tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03403f1300343031000c000f0300c400f1
noncomputable def c447tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc30ce0c00cc00e3000b30023c008300e
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c447t⟩
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tl.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tr.values = true := by
  decide +kernel
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 2) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 20746797217
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb463d43805c8000a1a01540a433c40550000302000a00014380028006ca9000a0051994000000328100000000600000518f1800000c78ca040550294665
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x352b0000b532ea40052d4c000028c797000b4a334ac05d0294933b210000100ed64000040301540a338f8aac8014a424210000100e56b0000403
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733902620722) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2940029463c1460000), (unpackWindows 10 3 5 0x5d4ad6d4ac5d480555ac8b21084200028000), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 2) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 2) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733902620722) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 20938797217
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03403f100034c00d300c43031000c000f0000c400f1
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc30ce0000c30033c008c00e300083002cc008300e
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 2) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 2) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 21002797217
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300d0000803f100034c00d300c43031000c000f0000c400f1
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003000fc300e0c33800033c008000e300083002cc008c00e
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 2) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 21066797217
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03403f1300343031000c000f0300c400f1
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc30ce0c00cc00e3000b30023c008300e
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 2) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 21194797217
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc000830cd0f334300d00fc4c00d30c34c331300c43031003c000303c0c0f330033c000f1
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f0f0cc003f0f338c30e0c33830333003b0cc2cf30b00c2cc008f002cc308300e
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 2) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 21322797217
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03403f1300343031000c000f0300c400f1
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc30ce0c0ccc00e3000b30023c008300e
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196610) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 2) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196610) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 21386797217
noncomputable def c454tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3000200fc4c00d0c0343031000c000f0300c400f1
noncomputable def c454tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0c0ccf033fc0cc300ecc008f0023003830ce
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3300), c454t⟩
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tl.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tr.values = true := by
  decide +kernel
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 2) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 21578797217
noncomputable def c455tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc43331003c40cf10c0c4cc31000c000f0300c43c31
noncomputable def c455tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf002c0008c002cc008330d0c034cc0d0f03400cd
noncomputable def c455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c455tll c455tlr
noncomputable def c455trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0c2ccc08f3023030b03023300b3c023f008c302
noncomputable def c455trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f0c0cc0333000fc330e0c038cc0e0f03830ce
noncomputable def c455tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c455trl c455trr
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199682) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c455t⟩
theorem c455tll_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tll.values = true := by
  decide +kernel
theorem c455tlr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tlr.values = true := by
  decide +kernel
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c455tll c455tlr (by decide +kernel) c455tll_closed c455tlr_closed
theorem c455trl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455trl.values = true := by
  decide +kernel
theorem c455trr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455trr.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c455trl c455trr (by decide +kernel) c455trl_closed c455trr_closed
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 2) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199682) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 21642797217
noncomputable def c456tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc4000d0f0c40331003c43031030c40031000c000f0300c4cc31
noncomputable def c456tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0080c02300083002cc008030d00008cc0d0c0340c0d0f0370002
noncomputable def c456tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c456tll c456tlr
noncomputable def c456trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30830c20cc0b33023cc080302c0c0b3c02330083c023f008c302
noncomputable def c456trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33000fc30ce000cc3033330383c0e30038300e0303800ce
noncomputable def c456tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c456trl c456trr
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199682) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c456t⟩
theorem c456tll_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tll.values = true := by
  decide +kernel
theorem c456tlr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tlr.values = true := by
  decide +kernel
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c456tll c456tlr (by decide +kernel) c456tll_closed c456tlr_closed
theorem c456trl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456trl.values = true := by
  decide +kernel
theorem c456trr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456trr.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c456trl c456trr (by decide +kernel) c456trl_closed c456trr_closed
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 2) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199682) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 21706797217
noncomputable def c457tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x462c0841534a8c021054db5ac0841534002801054d0150084153716b021054d0001568ca0400000032810000a68ca040002aad18000000000600000414d18000015ab460000280069a1
noncomputable def c457tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa8c420e9d90150083a78716b420e9d92a30083a766d6b420e9d9462d083a766d6b020e9d9c5ac083a76518b421054db5ad084153716b421054d2a31084153518b020e9d9
noncomputable def c457tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22617851213) c457tlll c457tllr
noncomputable def c457tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x316b021072a462c0841ca8a8c001072ac5ac0041ca918b001072ab5ac0841ca8002d6ad40e01660002068002c14d40e01500000c08002800040e000aaab503ad6b001072a
noncomputable def c457tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3169801083a462600420e8a89801083a0150aad70d805456b5c36b5a600420e8054020ac360151082b0d918b421072ab5ad0841cab16b421072a2a310841ca80544155c36
noncomputable def c457tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724777895722) c457tlrl c457tlrr
noncomputable def c457tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22617844193) c457tll c457tlr
noncomputable def c457trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d6b420ab56c5ad082ad5918b020ab56b5ac082ad5b16b020ab562a30082ad5ad69c21083ac5a708420e9189821083ab5a608420eb169821083a2a2708420e9189c21083a
noncomputable def c457trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x118b56b5b562a315ad6d5ad6b56b5b56462caad6d58a8c2ab5b56c5ad5ad6d58a8c4155b56b5acaad6d5b16b4155b562a31082ad5ad6b4155b56462d0556d5b16b2ab5b56
noncomputable def c457trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1205612882774) c457trll c457trlr
noncomputable def c457trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d6b4155adbc5ad0556b6d18b420aadbb5ad082ab6f16b420aadb2a31082ab6c002c155aa3000aaad6a8c00056b569700010555a5c0002ab5697000b082aa8c002d6b5aa3
noncomputable def c457trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x542ab5ae301515ad6b8c054420aae3462d5ad6b6ca8c56b5adb01510556b8ca8c2ab5adbb5ad5ad6b6f16b2ab5adb2a310556b6ed6b2ab5adb462caad6b6f16b56b5adb
noncomputable def c457trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1205612141275) c457trrl c457trrr
noncomputable def c457tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2139799) c457trl c457trr
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724106807354) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xad6aaad60aac21004200042b56aaad829b08281050000), (unpackWindows 7 3 5 0x546118b62d6b5ac02a00028000), c457t⟩
theorem c457tlll_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tlll.values = true := by
  decide +kernel
theorem c457tllr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tllr.values = true := by
  decide +kernel
theorem c457tll_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22617851213) c457tlll c457tllr (by decide +kernel) c457tlll_closed c457tllr_closed
theorem c457tlrl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tlrl.values = true := by
  decide +kernel
theorem c457tlrr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tlrr.values = true := by
  decide +kernel
theorem c457tlr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724777895722) c457tlrl c457tlrr (by decide +kernel) c457tlrl_closed c457tlrr_closed
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22617844193) c457tll c457tlr (by decide +kernel) c457tll_closed c457tlr_closed
theorem c457trll_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trll.values = true := by
  decide +kernel
theorem c457trlr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trlr.values = true := by
  decide +kernel
theorem c457trl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1205612882774) c457trll c457trlr (by decide +kernel) c457trll_closed c457trlr_closed
theorem c457trrl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trrl.values = true := by
  decide +kernel
theorem c457trrr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trrr.values = true := by
  decide +kernel
theorem c457trr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1205612141275) c457trrl c457trrr (by decide +kernel) c457trrl_closed c457trrr_closed
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2139799) c457trl c457trr (by decide +kernel) c457trl_closed c457trr_closed
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 2) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724106807354) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 21770797217
noncomputable def c458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc023038c0d00c0c3103c7002
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c458t⟩
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  decide +kernel
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 23434797217
noncomputable def c459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00830d3c370023cc40f100c0c310cc4c0d
noncomputable def c459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3038f0e000ccc2fc080c2c30bcc2
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c459t⟩
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tl.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tr.values = true := by
  decide +kernel
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 24714797217
noncomputable def c460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc008c0d3c34f3100c033030c40f1
noncomputable def c460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf0e030fcc2cc0bf02c308c0e
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c460t⟩
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tl.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tr.values = true := by
  decide +kernel
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 394837337
noncomputable def c461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00f002f008c0e30c40f100c000c3030c3d
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c461t⟩
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  decide +kernel
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 1034837337
noncomputable def c462tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3002f0080f130f4f3d3f30c3100c030c3330f31
noncomputable def c462tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3ffccf0ef0cff33cf0bfc2fc0b0c2f308c0e
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c462t⟩
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tl.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tr.values = true := by
  decide +kernel
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 1034837537
noncomputable def c463tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x429400562f000000032812a1400562f328502b1ba8000a00562f328500158bcce500ac6ea0b9402b1ba846500ac6ea000002b169400000000600000562d18001500ac6ea0a8502b1ba8
noncomputable def c463tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa0049f94a8500127e5465158df2a40545637ca92e5158df2a73945637ca9467358df28728cd637ca12e7358df28405cd637ca1000a001b284002d637ca12a3358df28739cd637ca1
noncomputable def c463tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73020033) c463tll c463tlr
noncomputable def c463trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1500ac54d8b94001554642b20002468002d62d40e017200024694ac800091a52b40000c08054000030242b40000c0b2850006ce942940049f94a850006ce94294001b3a4002800040e
noncomputable def c463trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x10a78000acb529e0002b2f39c82b145e2e720ac517919c82b145e015e0002b2c05c82b145e2a320ac517b2850000d56ce500055518a8500155464294000355b28c82b145e
noncomputable def c463tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1207959639366) c463trl c463trr
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3471675828197) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x2a0ac6b168000), (unpackWindows 15 3 5 0x19ce519c9739ca32546405ca14aca14542b39423282e5002a00028000), c463t⟩
theorem c463tll_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tll.values = true := by
  decide +kernel
theorem c463tlr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tlr.values = true := by
  decide +kernel
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73020033) c463tll c463tlr (by decide +kernel) c463tll_closed c463tlr_closed
theorem c463trl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463trl.values = true := by
  decide +kernel
theorem c463trr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463trr.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1207959639366) c463trl c463trr (by decide +kernel) c463trl_closed c463trr_closed
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 2) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3471675828197) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 1290853297
noncomputable def c464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc00bc0230380f100c00cc30c4c3d
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c464t⟩
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  decide +kernel
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 14090853297
noncomputable def c465tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x268f2a77686b8ca9dda18ef59756063bc65d580aef5975606a3ca9dda00035951282bb0004cc0003774a140000000c00000c74a140004e544a0aef197560
noncomputable def c465tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x583777da863b000c720580c77da8a9fde9de62a58c77da8a96dddf6a057f2a7798a9fca9de61ae37a77686a3de9dda268f7a77689b8de9dda057f7a7798
noncomputable def c465tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 167019968360) c465tlll c465tllr
noncomputable def c465tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x20aa9ddd7d00577d7e040169ddd7d5aa77d7d660a9df5f595aaa7775f40025445010050063c858ef7a58dc63bca96370aef7a58dc0000031404014031d3d
noncomputable def c465tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x38680ca3e18daa778f85f980523e15aa006b6e60a801adb98da0328f85f9a9de98d5aa00c76d636a9de98de1a032a635f980ca98de1aa77a6360a8031db5
noncomputable def c465tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 152069515661) c465tlrl c465tlrr
noncomputable def c465tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 46962202844) c465tll c465tlr
noncomputable def c465trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x15396046005c65811aab4000c1a005000203853c000c1a9b800050cbb625d65ed148000180bb600c65ed7e6a778f8402804e5ed00a97597b6ab8000602
noncomputable def c465trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x23680cb8a6e1a032e29aa5a5d6a96a96031aa585800c6a96160975aa59f9a9df876a96013aa5a68c0032525aa000b93a0a8002e4e7e600ce1d858004ea96
noncomputable def c465trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 391733318) c465trll c465trlr
noncomputable def c465trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x1a8f2a5ade9a3ca96b796ab5956d65aac655b5a0ab1956d682ad655b59ae00032ca5aa4e55b5a0a8002ec6e1aa77e2996a8002ec66a3000cb2a0a93956d6
noncomputable def c465trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x3b600cbba7ed8a77ee9c028033b7715fddd9bdaa7f7766f600aa77edde6e37a5ade15f31d9bda68f7a5ade9b8ca96b79a8f7a5ade6b8de96b7aa7cc766f6
noncomputable def c465trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 115480353502) c465trrl c465trrr
noncomputable def c465tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 152112593062) c465trl c465trr
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 242306900961) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 2 6 0xa77975032031de9ca9d65c654e5ddd31d01300c000), (unpackWindows 19 2 6 0x63b2bb9b86b882a5aa7e69a36a3160a9f15fe1a8daed8a9600a005000), c465t⟩
theorem c465tlll_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tlll.values = true := by
  decide +kernel
theorem c465tllr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tllr.values = true := by
  decide +kernel
theorem c465tll_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 167019968360) c465tlll c465tllr (by decide +kernel) c465tlll_closed c465tllr_closed
theorem c465tlrl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tlrl.values = true := by
  decide +kernel
theorem c465tlrr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tlrr.values = true := by
  decide +kernel
theorem c465tlr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 152069515661) c465tlrl c465tlrr (by decide +kernel) c465tlrl_closed c465tlrr_closed
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 46962202844) c465tll c465tlr (by decide +kernel) c465tll_closed c465tlr_closed
theorem c465trll_closed : every (GhostNGram.checkLocal c465M c465S 1) c465trll.values = true := by
  decide +kernel
theorem c465trlr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465trlr.values = true := by
  decide +kernel
theorem c465trl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 391733318) c465trll c465trlr (by decide +kernel) c465trll_closed c465trlr_closed
theorem c465trrl_closed : every (GhostNGram.checkLocal c465M c465S 1) c465trrl.values = true := by
  decide +kernel
theorem c465trrr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465trrr.values = true := by
  decide +kernel
theorem c465trr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 115480353502) c465trrl c465trrr (by decide +kernel) c465trrl_closed c465trrr_closed
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 1) c465tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 152112593062) c465trl c465trr (by decide +kernel) c465trl_closed c465trr_closed
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 242306900961) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 74853397
noncomputable def c466tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32ac8291ba8caa40a46ea0aac8291ba892b20a46ea0aa90291ba80000000060000046f118000000a45c524a90291ba8
noncomputable def c466tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x328192b31bc6ea32acc6f1ba800100a45ae32a946f1ba8000b1bc6ea0aa946f1ba892a51bc6ea0aacc6f1ba8
noncomputable def c466tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3626572712) c466tlll c466tllr
noncomputable def c466tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15955237cc906d400533240555237cc9549548df3255250014cc9000178de254000522dda1000a001b2a55950014cc9
noncomputable def c466tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x549548de3941b500148e5015548de39552500148e5549578df3255955e37cc9000a005239559500148e5
noncomputable def c466tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22915808457) c466tlrl c466tlrr
noncomputable def c466tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98710145) c466tll c466tlr
noncomputable def c466trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd8291536000a0001438002c6f150e0172000286800052378ed015578de3955255e378e5565578de3940550000302
noncomputable def c466trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x565578de5180555e37946549578de5195255237946565400525181b50014946015548de5195955237946
noncomputable def c466trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453041207622) c466trll c466trlr
noncomputable def c466trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaac829155e2aa40a4557a4a9029155ecaa40a4557b2ac8000a52caa4000294b6a90000a5292b2000294b6ac8000a52
noncomputable def c466trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x148b900e4acc6f155ecab31bc557b2a946f155ecab20a45578aa946f155e92a51bc5578aacc6f155e
noncomputable def c466trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2520208971102) c466trrl c466trrr
noncomputable def c466tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2519266757202) c466trl c466trr
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1483192105189) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f1bd23700291bc41488000), (unpackWindows 13 3 5 0x1bcab32564aace55292a455481b52b2a549402a80028000), c466t⟩
theorem c466tlll_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tlll.values = true := by
  decide +kernel
theorem c466tllr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tllr.values = true := by
  decide +kernel
theorem c466tll_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3626572712) c466tlll c466tllr (by decide +kernel) c466tlll_closed c466tllr_closed
theorem c466tlrl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tlrl.values = true := by
  decide +kernel
theorem c466tlrr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tlrr.values = true := by
  decide +kernel
theorem c466tlr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22915808457) c466tlrl c466tlrr (by decide +kernel) c466tlrl_closed c466tlrr_closed
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98710145) c466tll c466tlr (by decide +kernel) c466tll_closed c466tlr_closed
theorem c466trll_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trll.values = true := by
  decide +kernel
theorem c466trlr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trlr.values = true := by
  decide +kernel
theorem c466trl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453041207622) c466trll c466trlr (by decide +kernel) c466trll_closed c466trlr_closed
theorem c466trrl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trrl.values = true := by
  decide +kernel
theorem c466trrr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trrr.values = true := by
  decide +kernel
theorem c466trr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2520208971102) c466trrl c466trrr (by decide +kernel) c466trrl_closed c466trrr_closed
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2519266757202) c466trl c466trr (by decide +kernel) c466trl_closed c466trr_closed
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 2) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1483192105189) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 138853397
noncomputable def c467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303c00bc0230380f100c00cc30c4c3d
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c467t⟩
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  decide +kernel
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 202853397
noncomputable def c468tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2aa51a46ea24a94691ba8cab20a46ea0aac8291ba892b20a46ea0002c691ba892a40a46ea00028291ba82aa40a46ea000046f118000000000600000469118000000a45c532a90291ba8
noncomputable def c468tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1788ca0400052378950000000ca064acc6f1ba8cab31bc6ea00005223281caa51bc6ea0aa946f1ba892a51bc6ea32acc691ba82ab31a46ea24acc691ba8000b1bc6ea0aacc6f1ba8
noncomputable def c468tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3481413426088) c468tlll c468tllr
noncomputable def c468tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x549578df3255955e37cc9565548df3240555237cc9549548df3240555e37cc9549548d33255950014cc9015548d33240550014cc9000148b36840028006ca9549400533255955234cc9
noncomputable def c468tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x15955e378e5000148d23b40555e378e5549548de39559552378e5549578de39552552348e5565548d239559500148e50154005239552500148e5015548d239405552378e5
noncomputable def c468tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671172837) c468tlrl c468tlrr
noncomputable def c468tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98793621) c468tll c468tlr
noncomputable def c468trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15548d2519525523494654940052518004469163a01540052519595001494600371a468c805c8000a1a00360a468c8002c69150e000a0001438002829150e000b1bc5438004029163a
noncomputable def c468trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2aa40a4694a4a90291a5292b2000294b2a90000a522ab2000294b2ac8000a522aa400029495255e37946565578de5195955237946015548de5195255237946015578de51a4a90000a52
noncomputable def c468trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1483192092998) c468trll c468trlr
noncomputable def c468trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2ab20a4557a4ac829155e92a40a4557b2acc691a522aa40a4557b2a9029155e2ab31a4694a4a94691a52caa51a4694b2ac8291a522ab20a4694a4ac8291a522aa51a4694a4acc691a52
noncomputable def c468trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32acc6f155e000148b900caacc6f155e92a51bc557b2a946f155e92b31bc557a4acc69155ecab31a4557b2a9469155e2aa51a4557a4a9469155e2ab31a45578aa946f155e
noncomputable def c468trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3482281645406) c468trrl c468trrr
noncomputable def c468tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3481342122578) c468trl c468trr
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014530) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbc6f48de91a00148de31a441488000), (unpackWindows 11 3 5 0x195664ac9559caa52548aa92b2a549402a80028000), c468t⟩
theorem c468tlll_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tlll.values = true := by
  decide +kernel
theorem c468tllr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tllr.values = true := by
  decide +kernel
theorem c468tll_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3481413426088) c468tlll c468tllr (by decide +kernel) c468tlll_closed c468tllr_closed
theorem c468tlrl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tlrl.values = true := by
  decide +kernel
theorem c468tlrr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tlrr.values = true := by
  decide +kernel
theorem c468tlr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671172837) c468tlrl c468tlrr (by decide +kernel) c468tlrl_closed c468tlrr_closed
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98793621) c468tll c468tlr (by decide +kernel) c468tll_closed c468tlr_closed
theorem c468trll_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trll.values = true := by
  decide +kernel
theorem c468trlr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trlr.values = true := by
  decide +kernel
theorem c468trl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1483192092998) c468trll c468trlr (by decide +kernel) c468trll_closed c468trlr_closed
theorem c468trrl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trrl.values = true := by
  decide +kernel
theorem c468trrr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trrr.values = true := by
  decide +kernel
theorem c468trr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3482281645406) c468trrl c468trrr (by decide +kernel) c468trrl_closed c468trrr_closed
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3481342122578) c468trl c468trr (by decide +kernel) c468trl_closed c468trr_closed
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 2) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014530) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 394853397
noncomputable def c469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cc0e3c3b0c2cc0bf02f30b00230f4f3d3cc40300330c3103c7c02
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c469t⟩
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  decide +kernel
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 458853397
noncomputable def c470tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xac93eaa0aa8324faa82aae093eaa20ab824faa8baae093eaa0aa8024faa882a0093eaa0000330f180000000006000003eaf1800000093d852ea8024faa8
noncomputable def c470tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbaaefabeaa00000003281baa0fabeaa0aabbeafaa882aefabeaa0002beafaa82aa0fabeaa20abb24faa8baa0c93eaa0aabb24faa8baaec93eaa20a83eafaa8
noncomputable def c470tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244173167272) c470tlll c470tllr
noncomputable def c470tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x55d4f64af0405549f5bc155d4004af040553d92bc15414f64af040003d98795000a001aea400049f57950001878ca040003d88281000157d5e555050012bc1
noncomputable def c470tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15753d927dd015527d5f7557500127dd0154f649f755053d927dd55d557d6f0400280127dd55d527d6f0405555f5bc1541557d6f0550500127dd
noncomputable def c470tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444528741313) c470tlrl c470tlrr
noncomputable def c470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90059393) c470tll c470tlr
noncomputable def c470trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5414004a0f9575001283e000acc3d43805b800091a000b27b30880550000302000a000143950555f57dd55d527d5f7405555f57dd55d557d5f74002beaf50e
noncomputable def c470trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x82ae000252aeab800094a0154f6620fa0a8000094abaa0000252805555f583e541557d60f950549f583e55d4f64a0f805549f583e55d527d60f957555f583e
noncomputable def c470trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444515751998) c470trll c470trlr
noncomputable def c470trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2aa0c93d55a0a8324f5562aae093d55a0ab824f556baae093d558aa8024f55682a0093d55a0abc9ec94abaa127b2528aabc9ec94abaaf27b252aea8024f556
noncomputable def c470trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa849ec962000127b100caabbeaf55682aefabd55aeabbeaf5562aa0fabd55a0a83eaf5562aaec93d55a0abb24f556baaec93d55aea83eaf556
noncomputable def c470trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3206245840214) c470trrl c470trrr
noncomputable def c470tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244197927242) c470trl c470trr
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1444528740317) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xf662afac9f57b240049987beaf649e093e4f60000), (unpackWindows 11 3 5 0x1755e0ab9557baa10540aa82aea541402a80028000), c470t⟩
theorem c470tlll_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tlll.values = true := by
  decide +kernel
theorem c470tllr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tllr.values = true := by
  decide +kernel
theorem c470tll_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244173167272) c470tlll c470tllr (by decide +kernel) c470tlll_closed c470tllr_closed
theorem c470tlrl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tlrl.values = true := by
  decide +kernel
theorem c470tlrr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tlrr.values = true := by
  decide +kernel
theorem c470tlr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444528741313) c470tlrl c470tlrr (by decide +kernel) c470tlrl_closed c470tlrr_closed
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90059393) c470tll c470tlr (by decide +kernel) c470tll_closed c470tlr_closed
theorem c470trll_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trll.values = true := by
  decide +kernel
theorem c470trlr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trlr.values = true := by
  decide +kernel
theorem c470trl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444515751998) c470trll c470trlr (by decide +kernel) c470trll_closed c470trlr_closed
theorem c470trrl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trrl.values = true := by
  decide +kernel
theorem c470trrr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trrr.values = true := by
  decide +kernel
theorem c470trr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3206245840214) c470trrl c470trrr (by decide +kernel) c470trrl_closed c470trrr_closed
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244197927242) c470trl c470trr (by decide +kernel) c470trl_closed c470trr_closed
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 2) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1444528740317) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 522853397
noncomputable def c471tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2a24faa82aa0893eaa20ab824faa8baa0093eaa0aab824faa8baae093eaa0002824faa82aa0093eaa00003eaf18000000000600000224f1800000093d8520a8024faa8
noncomputable def c471tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32810001278ca060abbeafaa8baa0fabeaa0aabbeafaa8baaefabeaa0002beafaa82aa0fabeaa20aba24faa8baa0893eaa0aaba24faa8baae893eaa20a83eafaa8
noncomputable def c471tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244156390056) c471tlll c471tllr
noncomputable def c471tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5549f5bc1541527d6f055053112bc155d4004af040553112bc155d4c44af040028006ba90154004af0400049f57950000c418a040003112795000157d5e555050012bc1
noncomputable def c471tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15527d5f7550549f57dd0154c449f7550531127dd55d4c449f7405500127dd54140049f7557555f5bc1015557d6f0550555f5bc1000a0049f7557500127dd
noncomputable def c471tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474593512385) c471tlrl c471tlrr
noncomputable def c471tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90059393) c471tll c471tlr
noncomputable def c471trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55001283e5414004a0f805b800091a000a893d438002beaf50e000af6224680003d88302000a000143957555f57dd015557d5f7550555f57dd01540000c08002824f50e
noncomputable def c471trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ea8000094a2aae0002528aa8000094a541557d60f957555f583e82a0000252950549f583e55d527d60f9575311283e0154c44a0f9505311283e015527d60f805555f583e
noncomputable def c471trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474516035646) c471trll c471trlr
noncomputable def c471trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20ab824f556baae093d55aea8024f5562aa0093d55a0a8024f5562aae093d558aabbd8894a82aef62252a0a83d8894abaae0002528aa83d8894abaa0f62252aeabbd8894a
noncomputable def c471trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbaaefabd55800049ec403baa0fabd558aabbeaf55682aefabd55aeaba24f5562aa0fabd558aaba24f55682a0893d55aea8224f55682ae893d55a0a83eaf556
noncomputable def c471trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732327900502) c471trrl c471trrr
noncomputable def c471tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245059938634) c471trl c471trr
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474593511389) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2afac9f562240049f57a24f049f27b1ec40000), (unpackWindows 11 3 5 0x1755e0ab9557baa10540aa82aea541402a80028000), c471t⟩
theorem c471tlll_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tlll.values = true := by
  decide +kernel
theorem c471tllr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tllr.values = true := by
  decide +kernel
theorem c471tll_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244156390056) c471tlll c471tllr (by decide +kernel) c471tlll_closed c471tllr_closed
theorem c471tlrl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tlrl.values = true := by
  decide +kernel
theorem c471tlrr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tlrr.values = true := by
  decide +kernel
theorem c471tlr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474593512385) c471tlrl c471tlrr (by decide +kernel) c471tlrl_closed c471tlrr_closed
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90059393) c471tll c471tlr (by decide +kernel) c471tll_closed c471tlr_closed
theorem c471trll_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trll.values = true := by
  decide +kernel
theorem c471trlr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trlr.values = true := by
  decide +kernel
theorem c471trl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474516035646) c471trll c471trlr (by decide +kernel) c471trll_closed c471trlr_closed
theorem c471trrl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trrl.values = true := by
  decide +kernel
theorem c471trrr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trrr.values = true := by
  decide +kernel
theorem c471trr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732327900502) c471trrl c471trrr (by decide +kernel) c471trrl_closed c471trrr_closed
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245059938634) c471trl c471trr (by decide +kernel) c471trl_closed c471trr_closed
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 2) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474593511389) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 586853397
noncomputable def c472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc008c3d3cf4f3100c00cc30c40f1
noncomputable def c472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cf0e000fcc2cc0bf02c308c0e
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c472t⟩
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tl.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tr.values = true := by
  decide +kernel
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
