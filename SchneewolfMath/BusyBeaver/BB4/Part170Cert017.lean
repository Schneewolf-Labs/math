import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c1423M : Machine 4 := unpackMachine4 14668933577
noncomputable def c1423tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xad540cee7c0055033b9f02d540cee7c0b55007b9f0aaa20019390055007b9f0ad5401ee7c2aa880004e4001e001b360aa880004e4aaa200012300000000180571a00006000001b3b180571a0003260aa880064e4
noncomputable def c1423tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2800050eaab800676d400000d9dbdaab8000f6d6b5ae773aa92ab8000f6d4aae0019db5016b9dceaa6b5a8f73aa9000b9dceaa405a8f73aa900019d8ca040028f73aa92d6a3dceaa4b5ae773aa9
noncomputable def c1423tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1423tll c1423tlr
noncomputable def c1423trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb5a9b3b54ead6a0ced53805a9b3b54e016a0ced538b5a807b54ead6a01ed538b5a833b54ead54032791805500c9e462d540327918b550009e46000a6ced4380550009e46ad54002791805a807b54e
noncomputable def c1423trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2b5500d98ef015403663bcb5500d98ef2d5400663beb5500038ef015400663beb5500198ef000a001acacaae00066a7aab80019a9caae00006a701540000c0c00000d6797aab80001a9cb5500038ef
noncomputable def c1423tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2979259462990) c1423trl c1423trr
noncomputable def c1423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 674477326) c1423tl c1423tr
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x36760cec03d80d9003200180018000), (unpackWindows 10 3 5 0x2aae155cad6a5ad405ad6aa2d5402a80028000), c1423t⟩
theorem c1423tll_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423tll.values = true := by
  decide +kernel
theorem c1423tlr_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423tlr.values = true := by
  decide +kernel
theorem c1423tl_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1423tll c1423tlr (by decide +kernel) c1423tll_closed c1423tlr_closed
theorem c1423trl_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423trl.values = true := by
  decide +kernel
theorem c1423trr_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423trr.values = true := by
  decide +kernel
theorem c1423tr_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2979259462990) c1423trl c1423trr (by decide +kernel) c1423trl_closed c1423trr_closed
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 2) c1423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 674477326) c1423tl c1423tr (by decide +kernel) c1423tl_closed c1423tr_closed
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 14668941217
noncomputable def c1424tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f4f3f1fcfc400fd003c403f1000c03030cc0c033f1
noncomputable def c1424tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03f0c00c003f300fff0ce0c03830ce3c338c003
noncomputable def c1424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c1424tl c1424tr
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1424t⟩
theorem c1424tl_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424tl.values = true := by
  decide +kernel
theorem c1424tr_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424tr.values = true := by
  decide +kernel
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c1424tl c1424tr (by decide +kernel) c1424tl_closed c1424tr_closed
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 14669269217
noncomputable def c1425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303b003300c0fd00c0c3003c43c2
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1425t⟩
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425t.values = true := by
  decide +kernel
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 14669429217
noncomputable def c1426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0cec00cc0303f43c200c0c3003c4c0e
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1426t⟩
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 1) c1426t.values = true := by
  decide +kernel
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 14669909217
noncomputable def c1427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0c3cf0f303c00cc033c0cc0e03f43c23cc003030c033003c4f0e
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1427t⟩
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427t.values = true := by
  decide +kernel
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 14670069217
noncomputable def c1428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf080fd0308cc20cc40f100c0c303cc033d
noncomputable def c1428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c0f0c3cf0cc033038f0ec00f303
noncomputable def c1428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1428tl c1428tr
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1428t⟩
theorem c1428tl_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tl.values = true := by
  decide +kernel
theorem c1428tr_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428tr.values = true := by
  decide +kernel
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 1) c1428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1428tl c1428tr (by decide +kernel) c1428tl_closed c1428tr_closed
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 14670229217
noncomputable def c1429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf080020c080f100c0c303cc00fd
noncomputable def c1429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0c3cf0f3033c3b003300cf03
noncomputable def c1429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1429tl c1429tr
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1429t⟩
theorem c1429tl_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tl.values = true := by
  decide +kernel
theorem c1429tr_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tr.values = true := by
  decide +kernel
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1429tl c1429tr (by decide +kernel) c1429tl_closed c1429tr_closed
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 14670389217
noncomputable def c1430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c383c230380f100c0c303cc00fd
noncomputable def c1430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0c3cf0f303c00cc030c0cf03
noncomputable def c1430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1430tl c1430tr
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1430t⟩
theorem c1430tl_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tl.values = true := by
  decide +kernel
theorem c1430tr_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tr.values = true := by
  decide +kernel
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1430tl c1430tr (by decide +kernel) c1430tl_closed c1430tr_closed
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 14671029217
noncomputable def c1431tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfcbc0fd00fc833f2003c400fd000c03030cc0c0c0fd
noncomputable def c1431tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03f0c00c003f300fff0ce0c03830ce3c338c003
noncomputable def c1431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c1431tl c1431tr
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1431t⟩
theorem c1431tl_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431tl.values = true := by
  decide +kernel
theorem c1431tr_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431tr.values = true := by
  decide +kernel
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c1431tl c1431tr (by decide +kernel) c1431tl_closed c1431tr_closed
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 14671829217
noncomputable def c1432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303b003300c0fd00c0c3003c43f2
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1432t⟩
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432t.values = true := by
  decide +kernel
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 14671989217
noncomputable def c1433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fc8c0e3c380f100c0c303cc00fd
noncomputable def c1433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c3cf0cf03300c303cc0f0c3
noncomputable def c1433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c1433tl c1433tr
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1433t⟩
theorem c1433tl_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tl.values = true := by
  decide +kernel
theorem c1433tr_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tr.values = true := by
  decide +kernel
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c1433tl c1433tr (by decide +kernel) c1433tl_closed c1433tr_closed
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 14668957217
noncomputable def c1434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0e3c380f100c0c303cc00fd
noncomputable def c1434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c3cf0cf03300c303cc0f0c3
noncomputable def c1434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c1434tl c1434tr
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1434t⟩
theorem c1434tl_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tl.values = true := by
  decide +kernel
theorem c1434tr_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tr.values = true := by
  decide +kernel
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c1434tl c1434tr (by decide +kernel) c1434tl_closed c1434tr_closed
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 15949765337
noncomputable def c1435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0ec00cc0330c40f100c000c3033c02
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1435t⟩
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435t.values = true := by
  decide +kernel
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 15949765377
noncomputable def c1436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fcc0e000f00303c7c0200c0c0c30c400e
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1436t⟩
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436t.values = true := by
  decide +kernel
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 15949765577
noncomputable def c1437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0cec00cc0303c7c0200c0c3c30c4c0e
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1437t⟩
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437t.values = true := by
  decide +kernel
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 15950621217
noncomputable def c1438tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf0ff3c0f0f03fcc3ff30fc3c3fc303ccc3f030000c0f0303f0c3f330
noncomputable def c1438tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc340f0d003c40c0d00c343031030c7fff0fcfc0fff0000c43c31
noncomputable def c1438tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c1438tll c1438tlr
noncomputable def c1438trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0c8fc323ff3430323c0c833cd3cf343ccd0c334f0cd3f3343fcd
noncomputable def c1438trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c0c003f3300c3c0330c0c3c0e3000cff323ccc83f320c0383003
noncomputable def c1438tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1438trl c1438trr
noncomputable def c1438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c1438tl c1438tr
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1438t⟩
theorem c1438tll_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tll.values = true := by
  decide +kernel
theorem c1438tlr_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tlr.values = true := by
  decide +kernel
theorem c1438tl_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c1438tll c1438tlr (by decide +kernel) c1438tll_closed c1438tlr_closed
theorem c1438trl_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438trl.values = true := by
  decide +kernel
theorem c1438trr_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438trr.values = true := by
  decide +kernel
theorem c1438tr_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1438trl c1438trr (by decide +kernel) c1438trl_closed c1438trr_closed
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 2) c1438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c1438tl c1438tr (by decide +kernel) c1438tl_closed c1438tr_closed
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 15950637217
noncomputable def c1439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbcf13337ccdf0c40f100c3c3030c4cf1
noncomputable def c1439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ff00c03ff03b003300cc3f
noncomputable def c1439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1439tl c1439tr
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1439t⟩
theorem c1439tl_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tl.values = true := by
  decide +kernel
theorem c1439tr_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tr.values = true := by
  decide +kernel
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1439tl c1439tr (by decide +kernel) c1439tl_closed c1439tr_closed
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 15950701217
noncomputable def c1440tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7c3100c3c3030c40f1
noncomputable def c1440tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff7cfd0ff70fdffc4c3d03f4cfd
noncomputable def c1440tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1440tll c1440tlr
noncomputable def c1440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfffc3fc3ff03ff00c03f30ff0033f3bfce333bffdf0c8c0ef338c03
noncomputable def c1440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1440tl c1440tr
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1440t⟩
theorem c1440tll_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tll.values = true := by
  decide +kernel
theorem c1440tlr_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tlr.values = true := by
  decide +kernel
theorem c1440tl_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1440tll c1440tlr (by decide +kernel) c1440tll_closed c1440tlr_closed
theorem c1440tr_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tr.values = true := by
  decide +kernel
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1440tl c1440tr (by decide +kernel) c1440tl_closed c1440tr_closed
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 15950709217
noncomputable def c1441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcec33bc3233f7cfd30380f1c3c4c3100c3c30f0c4c3d
noncomputable def c1441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ffc0fcc3ff0fcc03f00ffcecf38fcec00c03f
noncomputable def c1441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c1441tl c1441tr
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1441t⟩
theorem c1441tl_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tl.values = true := by
  decide +kernel
theorem c1441tr_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tr.values = true := by
  decide +kernel
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c1441tl c1441tr (by decide +kernel) c1441tl_closed c1441tr_closed
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 15950717217
noncomputable def c1442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e33f7cfdf0cbc3100c3c3030c40f1
noncomputable def c1442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcc3f300fc0300ffc3f
noncomputable def c1442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c1442tl c1442tr
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1442t⟩
theorem c1442tl_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442tl.values = true := by
  decide +kernel
theorem c1442tr_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442tr.values = true := by
  decide +kernel
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 1) c1442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c1442tl c1442tr (by decide +kernel) c1442tl_closed c1442tr_closed
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 15951365337
noncomputable def c1443tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c80f1f0cbf323f30c3100c030c3330f31
noncomputable def c1443tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c0f0c3cf0cc033038f0ec00f303
noncomputable def c1443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1443tl c1443tr
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1443t⟩
theorem c1443tl_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tl.values = true := by
  decide +kernel
theorem c1443tr_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443tr.values = true := by
  decide +kernel
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 1) c1443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1443tl c1443tr (by decide +kernel) c1443tl_closed c1443tr_closed
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 15951365377
noncomputable def c1444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303830efccbcf2ffc8f3103c4fcc00c0ccc30c7c32
noncomputable def c1444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c300fc0c3c30c3c30c0f303000f003300cf03
noncomputable def c1444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1444tl c1444tr
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1444t⟩
theorem c1444tl_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tl.values = true := by
  decide +kernel
theorem c1444tr_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tr.values = true := by
  decide +kernel
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1444tl c1444tr (by decide +kernel) c1444tl_closed c1444tr_closed
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 15951365397
noncomputable def c1445tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3038cf1f3c7c3230c7c3100c0cccf3300f1
noncomputable def c1445tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03fc00cc03f00cc3f
noncomputable def c1445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1445tl c1445tr
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1445t⟩
theorem c1445tl_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tl.values = true := by
  decide +kernel
theorem c1445tr_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tr.values = true := by
  decide +kernel
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1445tl c1445tr (by decide +kernel) c1445tl_closed c1445tr_closed
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 17229765277
noncomputable def c1446t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303b003300c00200c000c03c4c02
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1446t⟩
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446t.values = true := by
  decide +kernel
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 17229765337
noncomputable def c1447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff003300cc0200c000c03c4c0e
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1447t⟩
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447t.values = true := by
  decide +kernel
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 17229765357
noncomputable def c1448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303b003300c0f100c000c00c4c02
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1448t⟩
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  decide +kernel
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 17229765377
noncomputable def c1449t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303b003300c00200c000c03c4c02
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1449t⟩
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 1) c1449t.values = true := by
  decide +kernel
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 17229765557
noncomputable def c1450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff003300cc0200c003c03c4c0e
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1450t⟩
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 1) c1450t.values = true := by
  decide +kernel
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 17229765577
noncomputable def c1451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c0f0c3300cf0ec00f3030308c023c0803c00c033003c4c0e
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1451t⟩
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 1) c1451t.values = true := by
  decide +kernel
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 17229973217
noncomputable def c1452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff003300cc0200c00f10034c0e
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1452t⟩
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452t.values = true := by
  decide +kernel
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 17230053217
noncomputable def c1453tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c43ff0cffc330f0000c000f00c3c00ff0
noncomputable def c1453tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0080ffd33ff403fd03fc4003d300f4c3fd
noncomputable def c1453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1453tll c1453tlr
noncomputable def c1453tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ffcc0ff30ffc003f0c00f3003300ff3fceccf383fcecc338300ecc03830ce0cf38c003
noncomputable def c1453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c1453tl c1453tr
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1453t⟩
theorem c1453tll_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453tll.values = true := by
  decide +kernel
theorem c1453tlr_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453tlr.values = true := by
  decide +kernel
theorem c1453tl_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1453tll c1453tlr (by decide +kernel) c1453tll_closed c1453tlr_closed
theorem c1453tr_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453tr.values = true := by
  decide +kernel
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 2) c1453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c1453tl c1453tr (by decide +kernel) c1453tl_closed c1453tr_closed
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 17230621217
noncomputable def c1454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c1454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf03c30f3c3c00cc033cc8c0e3c3b303
noncomputable def c1454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1454tl c1454tr
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1454t⟩
theorem c1454tl_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tl.values = true := by
  decide +kernel
theorem c1454tr_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454tr.values = true := by
  decide +kernel
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 1) c1454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1454tl c1454tr (by decide +kernel) c1454tl_closed c1454tr_closed
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 17230629217
noncomputable def c1455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303830e3f34c323ccbff003c7f3000c3c30f3c0ccd
noncomputable def c1455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c300fc0c3c30c3c30c0f303000f003300cf03
noncomputable def c1455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1455tl c1455tr
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1455t⟩
theorem c1455tl_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tl.values = true := by
  decide +kernel
theorem c1455tr_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455tr.values = true := by
  decide +kernel
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1455tl c1455tr (by decide +kernel) c1455tl_closed c1455tr_closed
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 17230701217
noncomputable def c1456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc323ff7ffd0ff4cfdf3f73fd3fc43f1cfc40f100c3c30c3c7ff1
noncomputable def c1456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff30fc03fc0ffc3f300ffcec00fcce3038cce3f3bc03
noncomputable def c1456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1456tl c1456tr
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1456t⟩
theorem c1456tl_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456tl.values = true := by
  decide +kernel
theorem c1456tr_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456tr.values = true := by
  decide +kernel
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1456tl c1456tr (by decide +kernel) c1456tl_closed c1456tr_closed
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 17230709217
noncomputable def c1457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03fc3cec00cc0333f4c3200c3c3003c4c0e
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1457t⟩
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457t.values = true := by
  decide +kernel
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 17230717217
noncomputable def c1458t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ff00ff003300f03f3038cfd30c80f100c3c30c3c4cce
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1458t⟩
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 1) c1458t.values = true := by
  decide +kernel
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 17231365337
noncomputable def c1459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30c03fcc0f003300cf033038c323cc80cc00c033003c4f0e
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1459t⟩
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459t.values = true := by
  decide +kernel
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 17231365357
noncomputable def c1460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c03f3fc8c0ec00c0f130c83cc00c00cc0cc4cf2
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1460t⟩
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460t.values = true := by
  decide +kernel
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 17231365377
noncomputable def c1461tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3320ccc83032003c403f1cc0c80ccc30f3000cc000c00cf030330cfcc
noncomputable def c1461tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33f33cfc003f3000c3003300fc300e0c33b33f2cc3cb3cf2cffc83cce
noncomputable def c1461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c1461tl c1461tr
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1461t⟩
theorem c1461tl_closed : every (GhostNGram.checkLocal c1461M c1461S 2) c1461tl.values = true := by
  decide +kernel
theorem c1461tr_closed : every (GhostNGram.checkLocal c1461M c1461S 2) c1461tr.values = true := by
  decide +kernel
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 2) c1461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c1461tl c1461tr (by decide +kernel) c1461tl_closed c1461tr_closed
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 17231365557
noncomputable def c1462tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c833f13cfc7f3f1f03f000f1000c000fc303f003f1
noncomputable def c1462tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03f0c00c003f300fff0ce0c03830ce3c338c003
noncomputable def c1462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1462tl c1462tr
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c1462t⟩
theorem c1462tl_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462tl.values = true := by
  decide +kernel
theorem c1462tr_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462tr.values = true := by
  decide +kernel
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 2) c1462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1462tl c1462tr (by decide +kernel) c1462tl_closed c1462tr_closed
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 17231365577
noncomputable def c1463tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff2ccfc80ff200fc83032cc0c833f2003c40ffc33ff000fc000c00ff0303f00ff1
noncomputable def c1463tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff303fcc3ff000fc3003cc00cc03fcff3b33ce0ff3b30ce0c03b300e0cf38c003
noncomputable def c1463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c1463tl c1463tr
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1463t⟩
theorem c1463tl_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463tl.values = true := by
  decide +kernel
theorem c1463tr_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463tr.values = true := by
  decide +kernel
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 2) c1463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c1463tl c1463tr (by decide +kernel) c1463tl_closed c1463tr_closed
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 17231573217
noncomputable def c1464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc30c03fcc0f003300cf033038c323cc80f100c03300334f0e
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1464t⟩
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464t.values = true := by
  decide +kernel
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 17231653217
noncomputable def c1465tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3303233ff43032303f40ff1003f40ffdcffc00ff00ffc033f0000c003f0ccfc000f1
noncomputable def c1465tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ffccfff300ff3003000fcc0ff3000c3fcecff3833cecc03b30ceccf383003
noncomputable def c1465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1465tl c1465tr
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1465t⟩
theorem c1465tl_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465tl.values = true := by
  decide +kernel
theorem c1465tr_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465tr.values = true := by
  decide +kernel
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 2) c1465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1465tl c1465tr (by decide +kernel) c1465tl_closed c1465tr_closed
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 21068813257
noncomputable def c1466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03fc00cc0e3338c0300340f10fc4cf000c00f003303cd
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1466t⟩
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 1) c1466t.values = true := by
  decide +kernel
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 21068813277
noncomputable def c1467t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f300c03f000cc0e333b0030f340f10fc4cf000c00f0033000e
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1467t⟩
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 1) c1467t.values = true := by
  decide +kernel
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 21068813457
noncomputable def c1468tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f3cf003f30f000c303003c0cf0
noncomputable def c1468tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc4cf1f3f00f1c3c7cf1
noncomputable def c1468tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1468tll c1468tlr
noncomputable def c1468trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03bfcd303b3cd3037c0d0f34fcd
noncomputable def c1468trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff03f30ffc03f33b003300c03f
noncomputable def c1468tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1468trl c1468trr
noncomputable def c1468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1468tl c1468tr
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1468t⟩
theorem c1468tll_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tll.values = true := by
  decide +kernel
theorem c1468tlr_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tlr.values = true := by
  decide +kernel
theorem c1468tl_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1468tll c1468tlr (by decide +kernel) c1468tll_closed c1468tlr_closed
theorem c1468trl_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468trl.values = true := by
  decide +kernel
theorem c1468trr_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468trr.values = true := by
  decide +kernel
theorem c1468tr_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1468trl c1468trr (by decide +kernel) c1468trl_closed c1468trr_closed
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1468tl c1468tr (by decide +kernel) c1468tl_closed c1468tr_closed
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 21068813477
noncomputable def c1469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ff0033038cce300c0f10fc4cf000c00f003f03cd
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1469t⟩
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469t.values = true := by
  decide +kernel
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 21069141217
noncomputable def c1470tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc031cc3c0f0f0000c4c0f0000c000f0c03c030f0
noncomputable def c1470tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcdccfc4000dc0034c3f1c03c403f1c0fc433f1
noncomputable def c1470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1470tll c1470tlr
noncomputable def c1470trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300eccf343002cc008c3cd3033403cdc0f3433cd
noncomputable def c1470trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03f000ff003f300fc3003cc338f0ce3000f3003
noncomputable def c1470tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1470trl c1470trr
noncomputable def c1470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c1470tl c1470tr
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30ccc00), c1470t⟩
theorem c1470tll_closed : every (GhostNGram.checkLocal c1470M c1470S 2) c1470tll.values = true := by
  decide +kernel
theorem c1470tlr_closed : every (GhostNGram.checkLocal c1470M c1470S 2) c1470tlr.values = true := by
  decide +kernel
theorem c1470tl_closed : every (GhostNGram.checkLocal c1470M c1470S 2) c1470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1470tll c1470tlr (by decide +kernel) c1470tll_closed c1470tlr_closed
theorem c1470trl_closed : every (GhostNGram.checkLocal c1470M c1470S 2) c1470trl.values = true := by
  decide +kernel
theorem c1470trr_closed : every (GhostNGram.checkLocal c1470M c1470S 2) c1470trr.values = true := by
  decide +kernel
theorem c1470tr_closed : every (GhostNGram.checkLocal c1470M c1470S 2) c1470tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1470trl c1470trr (by decide +kernel) c1470trl_closed c1470trr_closed
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 2) c1470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c1470tl c1470tr (by decide +kernel) c1470tl_closed c1470tr_closed
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 21069301217
noncomputable def c1471tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c4f0f0000c400f1303c030f0000c000f0c03c330f0
noncomputable def c1471tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cdc003400cdc033733f1c0fc4c3f10cfc4000d
noncomputable def c1471tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1471tll c1471tlr
noncomputable def c1471trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ec0008c0020c00b33cdc0f34c3cd0cf340002
noncomputable def c1471trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03f000ff003f300fc3003cc338f0ce3000f3003
noncomputable def c1471tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1471trl c1471trr
noncomputable def c1471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c1471tl c1471tr
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30ccc00), c1471t⟩
theorem c1471tll_closed : every (GhostNGram.checkLocal c1471M c1471S 2) c1471tll.values = true := by
  decide +kernel
theorem c1471tlr_closed : every (GhostNGram.checkLocal c1471M c1471S 2) c1471tlr.values = true := by
  decide +kernel
theorem c1471tl_closed : every (GhostNGram.checkLocal c1471M c1471S 2) c1471tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1471tll c1471tlr (by decide +kernel) c1471tll_closed c1471tlr_closed
theorem c1471trl_closed : every (GhostNGram.checkLocal c1471M c1471S 2) c1471trl.values = true := by
  decide +kernel
theorem c1471trr_closed : every (GhostNGram.checkLocal c1471M c1471S 2) c1471trr.values = true := by
  decide +kernel
theorem c1471tr_closed : every (GhostNGram.checkLocal c1471M c1471S 2) c1471tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1471trl c1471trr (by decide +kernel) c1471trl_closed c1471trr_closed
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 2) c1471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c1471tl c1471tr (by decide +kernel) c1471tl_closed c1471tr_closed
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 21069461217
noncomputable def c1472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcc0300fccce3008c0ec00c0cd0fc400d00c403003c0cf003c43cd
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1472t⟩
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472t.values = true := by
  decide +kernel
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 21069941217
noncomputable def c1473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcc0300fccce3008c0ec00c0cd0fc400d00c403003c0cf003c43cd
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1473t⟩
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 1) c1473t.values = true := by
  decide +kernel
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 21070101217
noncomputable def c1474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0fc400d033403100c00f033c00f1
noncomputable def c1474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc0300fc0030038c0e333b003
noncomputable def c1474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1474tl c1474tr
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1474t⟩
theorem c1474tl_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474tl.values = true := by
  decide +kernel
theorem c1474tr_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474tr.values = true := by
  decide +kernel
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1474tl c1474tr (by decide +kernel) c1474tl_closed c1474tr_closed
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 21070261217
noncomputable def c1475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcc0300fccce3008c0ec00c0cd0fc400d00c403003c0cf003c43cd
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1475t⟩
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 1) c1475t.values = true := by
  decide +kernel
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 21070581217
noncomputable def c1476tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00c730f03c3c00031c03c0c0f0000c0f030003c030f0
noncomputable def c1476tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x334000dc0034c00d30fc433f1c03c403f1c0fc733f1
noncomputable def c1476tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1476tll c1476tlr
noncomputable def c1476trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03833cdccf34303200f3703cd3033430cdcc334c3cd
noncomputable def c1476trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03f000ff003f300fc3003cc338f0ce3000f3003
noncomputable def c1476tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1476trl c1476trr
noncomputable def c1476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196813) c1476tl c1476tr
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30ccc00), c1476t⟩
theorem c1476tll_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476tll.values = true := by
  decide +kernel
theorem c1476tlr_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476tlr.values = true := by
  decide +kernel
theorem c1476tl_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1476tll c1476tlr (by decide +kernel) c1476tll_closed c1476tlr_closed
theorem c1476trl_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476trl.values = true := by
  decide +kernel
theorem c1476trr_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476trr.values = true := by
  decide +kernel
theorem c1476tr_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1476trl c1476trr (by decide +kernel) c1476trl_closed c1476trr_closed
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196813) c1476tl c1476tr (by decide +kernel) c1476tl_closed c1476tr_closed
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 21070741217
noncomputable def c1477tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xdfc0c400f100fc40031000c000f00c3c0f031
noncomputable def c1477tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f3000c3003000fc300e00f343032fc0c830ce
noncomputable def c1477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c1477tl c1477tr
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1477t⟩
theorem c1477tl_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477tl.values = true := by
  decide +kernel
theorem c1477tr_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477tr.values = true := by
  decide +kernel
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c1477tl c1477tr (by decide +kernel) c1477tl_closed c1477tr_closed
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 21070901217
noncomputable def c1478tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cd00fc4000d003340031000c000f00c3c000f1
noncomputable def c1478tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc3003000fc30ce3c0cbf0320c038c003
noncomputable def c1478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1478tl c1478tr
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1478t⟩
theorem c1478tl_closed : every (GhostNGram.checkLocal c1478M c1478S 2) c1478tl.values = true := by
  decide +kernel
theorem c1478tr_closed : every (GhostNGram.checkLocal c1478M c1478S 2) c1478tr.values = true := by
  decide +kernel
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 2) c1478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1478tl c1478tr (by decide +kernel) c1478tl_closed c1478tr_closed
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 21071541217
noncomputable def c1479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcc0300fccce30c8c0ec00c0cd0fc400d00c403003c0cf003c43cd
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1479t⟩
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 1) c1479t.values = true := by
  decide +kernel
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 21071701217
noncomputable def c1480tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3343f1003403100c00f033c00f1
noncomputable def c1480tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc0300fccce30c8c0e033b003
noncomputable def c1480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c1480tl c1480tr
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1480t⟩
theorem c1480tl_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tl.values = true := by
  decide +kernel
theorem c1480tr_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480tr.values = true := by
  decide +kernel
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c1480tl c1480tr (by decide +kernel) c1480tl_closed c1480tr_closed
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 21071861217
noncomputable def c1481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcd0f340f10fc400d0fc0ff000c00f033c0031
noncomputable def c1481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03f03ff0ffc00cc033038cce3f3803f
noncomputable def c1481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1481tl c1481tr
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1481t⟩
theorem c1481tl_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481tl.values = true := by
  decide +kernel
theorem c1481tr_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481tr.values = true := by
  decide +kernel
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1481tl c1481tr (by decide +kernel) c1481tl_closed c1481tr_closed
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 21068829217
noncomputable def c1482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0ff0030338cce300c3f10f34cf000c00f003c4c0e
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1482t⟩
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 1) c1482t.values = true := by
  decide +kernel
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 21068837217
noncomputable def c1483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e03c43f10f343f000c00f033c0ff0
noncomputable def c1483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffc03f3f3b003300f03f
noncomputable def c1483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1483tl c1483tr
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1483t⟩
theorem c1483tl_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483tl.values = true := by
  decide +kernel
theorem c1483tr_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483tr.values = true := by
  decide +kernel
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 1) c1483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1483tl c1483tr (by decide +kernel) c1483tl_closed c1483tr_closed
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 21068853217
noncomputable def c1484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0e33383f10f34c0e33c0ff000c033003c00f1
noncomputable def c1484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffc03fc0ff33f3c0f0c3c00cc03cc0f3c3
noncomputable def c1484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1484tl c1484tr
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1484t⟩
theorem c1484tl_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484tl.values = true := by
  decide +kernel
theorem c1484tr_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484tr.values = true := by
  decide +kernel
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 1) c1484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1484tl c1484tr (by decide +kernel) c1484tl_closed c1484tr_closed
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
noncomputable def c1485M : Machine 4 := unpackMachine4 21069181217
noncomputable def c1485tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c4f031300c7c0310c0c4f0f0fc3c030f0000c000f0cc3c00031
noncomputable def c1485tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf331fccc7fc310ccc733310f0c73c31030c4cc31f30c4fc31
noncomputable def c1485tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c1485tlll c1485tllr
noncomputable def c1485tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x34c00d00fc4c3f1f0fc4ff31ffcc43f3133cc7cf31cfcc400f1
noncomputable def c1485tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc0dff037cc0d0f0373c0dfc0340c0d0c037300d3c034cc0d
noncomputable def c1485tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245773) c1485tlrl c1485tlrr
noncomputable def c1485tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c1485tll c1485tlr
noncomputable def c1485trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f3433cdf033403cd30f34ff0dffc343f0d33c37cf0dcfc34c0cd
noncomputable def c1485trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc020fc083c02cf008fc02cc008f0023cf37f3cd0c00bf002
noncomputable def c1485trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c1485trll c1485trlr
noncomputable def c1485trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0e0c338f3c2fcf08300efc30833c23fc0bff023c30b33c2
noncomputable def c1485trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03f330fccf03000fcc03f3300c3c033000c3003cc00f3c03
noncomputable def c1485trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c1485trrl c1485trrr
noncomputable def c1485tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212738) c1485trl c1485trr
noncomputable def c1485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3853) c1485tl c1485tr
noncomputable def c1485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 7 3 2 0x3f3f30fc300), c1485t⟩
theorem c1485tlll_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tlll.values = true := by
  decide +kernel
theorem c1485tllr_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tllr.values = true := by
  decide +kernel
theorem c1485tll_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c1485tlll c1485tllr (by decide +kernel) c1485tlll_closed c1485tllr_closed
theorem c1485tlrl_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tlrl.values = true := by
  decide +kernel
theorem c1485tlrr_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tlrr.values = true := by
  decide +kernel
theorem c1485tlr_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245773) c1485tlrl c1485tlrr (by decide +kernel) c1485tlrl_closed c1485tlrr_closed
theorem c1485tl_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c1485tll c1485tlr (by decide +kernel) c1485tll_closed c1485tlr_closed
theorem c1485trll_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485trll.values = true := by
  decide +kernel
theorem c1485trlr_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485trlr.values = true := by
  decide +kernel
theorem c1485trl_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c1485trll c1485trlr (by decide +kernel) c1485trll_closed c1485trlr_closed
theorem c1485trrl_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485trrl.values = true := by
  decide +kernel
theorem c1485trrr_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485trrr.values = true := by
  decide +kernel
theorem c1485trr_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c1485trrl c1485trrr (by decide +kernel) c1485trrl_closed c1485trrr_closed
theorem c1485tr_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212738) c1485trl c1485trr (by decide +kernel) c1485trl_closed c1485trr_closed
theorem c1485t_closed : every (GhostNGram.checkLocal c1485M c1485S 2) c1485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3853) c1485tl c1485tr (by decide +kernel) c1485tl_closed c1485tr_closed
noncomputable def c1485 : VerifiedNonhalting4 := ⟨c1485M,
  GhostNGram.check_neverHalts c1485M c1485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1485t_closed)⟩
noncomputable def c1486M : Machine 4 := unpackMachine4 21069341217
noncomputable def c1486tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c0c43031cc0c4c031000c70031f00c4f0f00c3c330f0303c00030003c300f0f03c3f0f0
noncomputable def c1486tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffcc73f313fcc7cf31c3cc4cf310fcc7fc31cf0c4fc31f30c40c31c30c4cc310f0c40f31
noncomputable def c1486tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c1486tlll c1486tllr
noncomputable def c1486tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c034300dcc034c00d00037000df0034f3f10cfc733f130fc700f100fc703f1f0fc7f3f1
noncomputable def c1486tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff0d0fc373f0d33c340f0dc3c37cf0d3f0343c0dcf034cc0d030370c0df3037fc0d
noncomputable def c1486tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c1486tlrl c1486tlrr
noncomputable def c1486tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1486tll c1486tlr
noncomputable def c1486trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc00b30023c00bc002c0008c0020c00bf3cdccf34f3cdf0f3403cdc0f34c3cd0cf340002
noncomputable def c1486trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff02cfc08ff02f3c0b0f0233c083f02ff00b3c023f00bcc02c3008cc020f0080f02
noncomputable def c1486trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c1486trll c1486trlr
noncomputable def c1486trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c33830cecc338c0ce0033b00cef0338300e3cf0bf3c20cf0b03c230f0bc3c2ccf083c0e
noncomputable def c1486trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cc3fc30fccc3ff00ff003f300fc0c3f33c0c3c03cf00f30033000c30033300c003f
noncomputable def c1486trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c1486trrl c1486trrr
noncomputable def c1486tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c1486trl c1486trr
noncomputable def c1486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261901) c1486tl c1486tr
noncomputable def c1486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1486t⟩
theorem c1486tlll_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486tlll.values = true := by
  decide +kernel
theorem c1486tllr_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486tllr.values = true := by
  decide +kernel
theorem c1486tll_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c1486tlll c1486tllr (by decide +kernel) c1486tlll_closed c1486tllr_closed
theorem c1486tlrl_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486tlrl.values = true := by
  decide +kernel
theorem c1486tlrr_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486tlrr.values = true := by
  decide +kernel
theorem c1486tlr_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c1486tlrl c1486tlrr (by decide +kernel) c1486tlrl_closed c1486tlrr_closed
theorem c1486tl_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1486tll c1486tlr (by decide +kernel) c1486tll_closed c1486tlr_closed
theorem c1486trll_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486trll.values = true := by
  decide +kernel
theorem c1486trlr_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486trlr.values = true := by
  decide +kernel
theorem c1486trl_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c1486trll c1486trlr (by decide +kernel) c1486trll_closed c1486trlr_closed
theorem c1486trrl_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486trrl.values = true := by
  decide +kernel
theorem c1486trrr_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486trrr.values = true := by
  decide +kernel
theorem c1486trr_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c1486trrl c1486trrr (by decide +kernel) c1486trrl_closed c1486trrr_closed
theorem c1486tr_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c1486trl c1486trr (by decide +kernel) c1486trl_closed c1486trr_closed
theorem c1486t_closed : every (GhostNGram.checkLocal c1486M c1486S 2) c1486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261901) c1486tl c1486tr (by decide +kernel) c1486tl_closed c1486tr_closed
noncomputable def c1486 : VerifiedNonhalting4 := ⟨c1486M,
  GhostNGram.check_neverHalts c1486M c1486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1486t_closed)⟩
noncomputable def c1487M : Machine 4 := unpackMachine4 21069501217
noncomputable def c1487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc203c43f10f34ff000c00f033c0331
noncomputable def c1487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff00ff03fc3ff0033038cce3f38c03
noncomputable def c1487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1487tl c1487tr
noncomputable def c1487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1487t⟩
theorem c1487tl_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487tl.values = true := by
  decide +kernel
theorem c1487tr_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487tr.values = true := by
  decide +kernel
theorem c1487t_closed : every (GhostNGram.checkLocal c1487M c1487S 1) c1487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1487tl c1487tr (by decide +kernel) c1487tl_closed c1487tr_closed
noncomputable def c1487 : VerifiedNonhalting4 := ⟨c1487M,
  GhostNGram.check_neverHalts c1487M c1487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1487t_closed)⟩
noncomputable def c1488M : Machine 4 := unpackMachine4 21069981217
noncomputable def c1488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc23c08cc20f3400d0c34c0203c40310cc4cf000c00f03fc03f1
noncomputable def c1488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0ff3c300ff33f3c0cc03cc0cfce3c38ccec00f0c3
noncomputable def c1488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1488tl c1488tr
noncomputable def c1488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1488t⟩
theorem c1488tl_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tl.values = true := by
  decide +kernel
theorem c1488tr_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488tr.values = true := by
  decide +kernel
theorem c1488t_closed : every (GhostNGram.checkLocal c1488M c1488S 1) c1488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1488tl c1488tr (by decide +kernel) c1488tl_closed c1488tr_closed
noncomputable def c1488 : VerifiedNonhalting4 := ⟨c1488M,
  GhostNGram.check_neverHalts c1488M c1488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1488t_closed)⟩
noncomputable def c1489M : Machine 4 := unpackMachine4 21070141217
noncomputable def c1489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfce3c38cce3038cc23f0830e0fc433103c4cf000c00f03fc03cd
noncomputable def c1489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0ff3c300ff33fc30cf03030c303c00cc03cc0c3c3
noncomputable def c1489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1489tl c1489tr
noncomputable def c1489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1489t⟩
theorem c1489tl_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489tl.values = true := by
  decide +kernel
theorem c1489tr_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489tr.values = true := by
  decide +kernel
theorem c1489t_closed : every (GhostNGram.checkLocal c1489M c1489S 1) c1489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1489tl c1489tr (by decide +kernel) c1489tl_closed c1489tr_closed
noncomputable def c1489 : VerifiedNonhalting4 := ⟨c1489M,
  GhostNGram.check_neverHalts c1489M c1489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1489t_closed)⟩
noncomputable def c1490M : Machine 4 := unpackMachine4 21070301217
noncomputable def c1490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0e3338fc20f34cc2303833103c4cf000c00f03fc03f1
noncomputable def c1490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffc0fc33fccff0c3cf0f303c00cc033c0c03f
noncomputable def c1490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1490tl c1490tr
noncomputable def c1490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1490t⟩
theorem c1490tl_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tl.values = true := by
  decide +kernel
theorem c1490tr_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490tr.values = true := by
  decide +kernel
theorem c1490t_closed : every (GhostNGram.checkLocal c1490M c1490S 1) c1490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1490tl c1490tr (by decide +kernel) c1490tl_closed c1490tr_closed
noncomputable def c1490 : VerifiedNonhalting4 := ⟨c1490M,
  GhostNGram.check_neverHalts c1490M c1490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1490t_closed)⟩
noncomputable def c1491M : Machine 4 := unpackMachine4 21070781217
noncomputable def c1491tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x8ca58e15000016396385400003963850100001a443140400002963850100002364e1405f1470000050155d7c00001404000521a8d9300000000000c00000021a443001c51c0000140400000000c501
noncomputable def c1491tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x555321a816554d54c86a059545553816396554d54ce58e59540005816396554d54e058e595400056a32965500014e58e595401556a058e4d005556396393554d558e58e4d55355a8163934555339639655
noncomputable def c1491tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1781943829) c1491tll c1491tlr
noncomputable def c1491trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x521a44c0e4d57400007c89d7c50000070255354021a823451c500000702000140000303954d521a813590055486a3299401558163935900554e58e4d6554d53963935955356058e4d6554d500021d69
noncomputable def c1491trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x14000868cc014c0086a3474d54c021a5608014c0000080300000021a445c55536a05953a4d54da81654e8555358e5953a00016329654e8000558e5953a4d54d639654e800056a36553a
noncomputable def c1491tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 93815535359274) c1491trl c1491trr
noncomputable def c1491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1466365547353) c1491tl c1491tr
noncomputable def c1491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x86a321a80021a6a365a81658e5a329621a46058e39639a8ca000200000), (unpackWindows 12 3 6 0x55d7d355d5535401554d54c55537c51c714775f1451c5000140000), c1491t⟩
theorem c1491tll_closed : every (GhostNGram.checkLocal c1491M c1491S 2) c1491tll.values = true := by
  decide +kernel
theorem c1491tlr_closed : every (GhostNGram.checkLocal c1491M c1491S 2) c1491tlr.values = true := by
  decide +kernel
theorem c1491tl_closed : every (GhostNGram.checkLocal c1491M c1491S 2) c1491tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1781943829) c1491tll c1491tlr (by decide +kernel) c1491tll_closed c1491tlr_closed
theorem c1491trl_closed : every (GhostNGram.checkLocal c1491M c1491S 2) c1491trl.values = true := by
  decide +kernel
theorem c1491trr_closed : every (GhostNGram.checkLocal c1491M c1491S 2) c1491trr.values = true := by
  decide +kernel
theorem c1491tr_closed : every (GhostNGram.checkLocal c1491M c1491S 2) c1491tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 93815535359274) c1491trl c1491trr (by decide +kernel) c1491trl_closed c1491trr_closed
theorem c1491t_closed : every (GhostNGram.checkLocal c1491M c1491S 2) c1491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1466365547353) c1491tl c1491tr (by decide +kernel) c1491tl_closed c1491tr_closed
noncomputable def c1491 : VerifiedNonhalting4 := ⟨c1491M,
  GhostNGram.check_neverHalts c1491M c1491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1491t_closed)⟩
noncomputable def c1492M : Machine 4 := unpackMachine4 21070941217
noncomputable def c1492tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300d3c03403f103cc400f100037f0f0000c430f0000c000f03c3c00c31
noncomputable def c1492tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf37f3cdffc3403cd0cf340f0d0fc34fc0d030343c0dff034ff0d
noncomputable def c1492tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c1492tll c1492tlr
noncomputable def c1492trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300e0f038f3f2ffcc833f2fcfcbfc320fcc83c323c0cbf0323f0c8ff32
noncomputable def c1492trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x330ffcc3f000fcc03ff00fccc030f00cc0033c33bf0ce0c00ccf03
noncomputable def c1492tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1492trl c1492trr
noncomputable def c1492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1492tl c1492tr
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 4 3 2 0xfcf0c0), c1492t⟩
theorem c1492tll_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tll.values = true := by
  decide +kernel
theorem c1492tlr_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tlr.values = true := by
  decide +kernel
theorem c1492tl_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c1492tll c1492tlr (by decide +kernel) c1492tll_closed c1492tlr_closed
theorem c1492trl_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492trl.values = true := by
  decide +kernel
theorem c1492trr_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492trr.values = true := by
  decide +kernel
theorem c1492tr_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1492trl c1492trr (by decide +kernel) c1492trl_closed c1492trr_closed
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 2) c1492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1492tl c1492tr (by decide +kernel) c1492tl_closed c1492tr_closed
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 21071581217
noncomputable def c1493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf203c43f10f34ff000c00f033c0331
noncomputable def c1493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff00ff03fc3ff0033038cce3f38c03
noncomputable def c1493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1493tl c1493tr
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1493t⟩
theorem c1493tl_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493tl.values = true := by
  decide +kernel
theorem c1493tr_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493tr.values = true := by
  decide +kernel
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1493tl c1493tr (by decide +kernel) c1493tl_closed c1493tr_closed
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 21071741217
noncomputable def c1494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf23fc80f10fc43cd0fc0ff000c00f033c0331
noncomputable def c1494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ffc00cc0333383ce3f3803f
noncomputable def c1494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1494tl c1494tr
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1494t⟩
theorem c1494tl_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tl.values = true := by
  decide +kernel
theorem c1494tr_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tr.values = true := by
  decide +kernel
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1494tl c1494tr (by decide +kernel) c1494tl_closed c1494tr_closed
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 21071901217
noncomputable def c1495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80f10fc43cd0fc0ff000c00f033c0331
noncomputable def c1495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fc3fc3ffc00cc033038cce3f3803f
noncomputable def c1495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1495tl c1495tr
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1495t⟩
theorem c1495tl_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495tl.values = true := by
  decide +kernel
theorem c1495tr_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495tr.values = true := by
  decide +kernel
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1495tl c1495tr (by decide +kernel) c1495tl_closed c1495tr_closed
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 21069029217
noncomputable def c1496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30203c43f10f343f000c00f033c0ff0
noncomputable def c1496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcc033338fcec00c03f
noncomputable def c1496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1496tl c1496tr
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1496t⟩
theorem c1496tl_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496tl.values = true := by
  decide +kernel
theorem c1496tr_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496tr.values = true := by
  decide +kernel
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1496tl c1496tr (by decide +kernel) c1496tl_closed c1496tr_closed
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 21069189217
noncomputable def c1497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc083f10f34ff000c00f033c00f1
noncomputable def c1497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcc033338fcec00c03f
noncomputable def c1497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1497tl c1497tr
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1497t⟩
theorem c1497tl_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tl.values = true := by
  decide +kernel
theorem c1497tr_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497tr.values = true := by
  decide +kernel
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1497tl c1497tr (by decide +kernel) c1497tl_closed c1497tr_closed
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 21069349217
noncomputable def c1498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xe30380c20f343020f08ff003c4cf000c00f00fc03f1
noncomputable def c1498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0fc0ffc3ff003300cfce33383ce000c03f
noncomputable def c1498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c1498tl c1498tr
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1498t⟩
theorem c1498tl_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tl.values = true := by
  decide +kernel
theorem c1498tr_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498tr.values = true := by
  decide +kernel
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 1) c1498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c1498tl c1498tr (by decide +kernel) c1498tl_closed c1498tr_closed
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 21069509217
noncomputable def c1499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce000cf0e0c08c0e33380f10fc4cf000c00f03fc03cd
noncomputable def c1499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03fcf0c03fccfc0c3c30f303300c3033c0c3c3
noncomputable def c1499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c1499tl c1499tr
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1499t⟩
theorem c1499tl_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tl.values = true := by
  decide +kernel
theorem c1499tr_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499tr.values = true := by
  decide +kernel
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c1499tl c1499tr (by decide +kernel) c1499tl_closed c1499tr_closed
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 21069829217
noncomputable def c1500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0e33383cd0c08c0e3fc00f100c00f033c03f1
noncomputable def c1500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffc03fc0ff33f3c0f0c3c00cc03cc0f3c3
noncomputable def c1500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1500tl c1500tr
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1500t⟩
theorem c1500tl_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tl.values = true := by
  decide +kernel
theorem c1500tr_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500tr.values = true := by
  decide +kernel
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 1) c1500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1500tl c1500tr (by decide +kernel) c1500tl_closed c1500tr_closed
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 21069989217
noncomputable def c1501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c08c0e30083cd00083020fc403103c4cf000c00f03fc000d
noncomputable def c1501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03fcf0c03fccff3033c0f0033338fce300f0c3
noncomputable def c1501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1501tl c1501tr
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1501t⟩
theorem c1501tl_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tl.values = true := by
  decide +kernel
theorem c1501tr_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tr.values = true := by
  decide +kernel
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1501tl c1501tr (by decide +kernel) c1501tl_closed c1501tr_closed
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 21070149217
noncomputable def c1502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c38cce000830230380f10fc4cf000c00f03fc03cd
noncomputable def c1502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffc03fc0ff33f3c0f0c3c00cc03cc0f3c3
noncomputable def c1502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1502tl c1502tr
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1502t⟩
theorem c1502tl_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tl.values = true := by
  decide +kernel
theorem c1502tr_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502tr.values = true := by
  decide +kernel
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1502tl c1502tr (by decide +kernel) c1502tl_closed c1502tr_closed
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 21070309217
noncomputable def c1503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3338fce0c08c0e3c380f10fc4cf000c00f03fc03cd
noncomputable def c1503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffc03fc0ff33f3c0f0c3c00cc03cc0f3c3
noncomputable def c1503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1503tl c1503tr
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1503t⟩
theorem c1503tl_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503tl.values = true := by
  decide +kernel
theorem c1503tr_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503tr.values = true := by
  decide +kernel
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 1) c1503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1503tl c1503tr (by decide +kernel) c1503tl_closed c1503tr_closed
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 21070629217
noncomputable def c1504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc83f10f34ff000c00f033c00f1
noncomputable def c1504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcc033338fcec00c03f
noncomputable def c1504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1504tl c1504tr
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1504t⟩
theorem c1504tl_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tl.values = true := by
  decide +kernel
theorem c1504tr_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tr.values = true := by
  decide +kernel
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1504tl c1504tr (by decide +kernel) c1504tl_closed c1504tr_closed
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 21070789217
noncomputable def c1505tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3830ce0c03833cd03cc83c0e0cfc400f100fc430f0000c000f03c3c003cd
noncomputable def c1505tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330ffcc3f300fc03c3000ffc03f03c0ccc030f00c30030000cc0030300ccf03
noncomputable def c1505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c1505tl c1505tr
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0xf0c0), c1505t⟩
theorem c1505tl_closed : every (GhostNGram.checkLocal c1505M c1505S 2) c1505tl.values = true := by
  decide +kernel
theorem c1505tr_closed : every (GhostNGram.checkLocal c1505M c1505S 2) c1505tr.values = true := by
  decide +kernel
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 2) c1505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c1505tl c1505tr (by decide +kernel) c1505tl_closed c1505tr_closed
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 21070949217
noncomputable def c1506tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3830ce0c0380f320cfc83c0e00f3400f100fc430f0000c000f03c3c033cd
noncomputable def c1506tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x330ffcc3f300fc03c3000ffc03f03c0ccc030f00c30030000cc0030300ccf03
noncomputable def c1506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c1506tl c1506tr
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0xf0c0), c1506t⟩
theorem c1506tl_closed : every (GhostNGram.checkLocal c1506M c1506S 2) c1506tl.values = true := by
  decide +kernel
theorem c1506tr_closed : every (GhostNGram.checkLocal c1506M c1506S 2) c1506tr.values = true := by
  decide +kernel
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 2) c1506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c1506tl c1506tr (by decide +kernel) c1506tl_closed c1506tr_closed
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 21071109217
noncomputable def c1507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcec00cf0e0cc8c0e33380f10fc4cf000c00f03fc03cd
noncomputable def c1507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffc0fc33fccff3c33f0f0c3cc0cf03330c03f
noncomputable def c1507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c1507tl c1507tr
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1507t⟩
theorem c1507tl_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tl.values = true := by
  decide +kernel
theorem c1507tr_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tr.values = true := by
  decide +kernel
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c1507tl c1507tr (by decide +kernel) c1507tl_closed c1507tr_closed
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 21071429217
noncomputable def c1508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0e33383cd0cc8c0e3fc00f100c00f033c03f1
noncomputable def c1508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffc03fc0ff33f3c0f0c3c00cc03cc0f3c3
noncomputable def c1508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1508tl c1508tr
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1508t⟩
theorem c1508tl_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508tl.values = true := by
  decide +kernel
theorem c1508tr_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508tr.values = true := by
  decide +kernel
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1508tl c1508tr (by decide +kernel) c1508tl_closed c1508tr_closed
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 21071589217
noncomputable def c1509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0e33383cd0cc8c0e3fc00f100c00f033c03f1
noncomputable def c1509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffc03fc0ff33f3c0f0c3c00cc03cc0f3c3
noncomputable def c1509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c1509tl c1509tr
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1509t⟩
theorem c1509tl_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509tl.values = true := by
  decide +kernel
theorem c1509tr_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509tr.values = true := by
  decide +kernel
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c1509tl c1509tr (by decide +kernel) c1509tl_closed c1509tr_closed
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 21071749217
noncomputable def c1510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e0cc80f20fc80f10fc4cf000c00f03fc03cd
noncomputable def c1510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff00ff03fccfcf03c30cc033f3b003cc0f3c3
noncomputable def c1510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1510tl c1510tr
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1510t⟩
theorem c1510tl_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510tl.values = true := by
  decide +kernel
theorem c1510tr_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510tr.values = true := by
  decide +kernel
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1510tl c1510tr (by decide +kernel) c1510tl_closed c1510tr_closed
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 21071909217
noncomputable def c1511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce000cf0e0cc8c0e33380f10fc4cf000c00f03fc03cd
noncomputable def c1511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff00ff03fccfc0c3c30f303300c3033c0f3c3
noncomputable def c1511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c1511tl c1511tr
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1511t⟩
theorem c1511tl_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511tl.values = true := by
  decide +kernel
theorem c1511tr_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511tr.values = true := by
  decide +kernel
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c1511tl c1511tr (by decide +kernel) c1511tl_closed c1511tr_closed
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 21068877217
noncomputable def c1512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f380033038f0e33380f10fc4cf000c00f03fc03cd
noncomputable def c1512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcffc03fc0ff33f3c0f0c3300c303cc0f3c3
noncomputable def c1512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c1512tl c1512tr
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1512t⟩
theorem c1512tl_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tl.values = true := by
  decide +kernel
theorem c1512tr_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tr.values = true := by
  decide +kernel
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c1512tl c1512tr (by decide +kernel) c1512tl_closed c1512tr_closed
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 21068893277
noncomputable def c1513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff4ff1ffc43f103c70f1cfc4ccc03330cc33c003003c30f0f3c3ccc
noncomputable def c1513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3fc0fcc3ff00f003300c03ff338c0e333800e3ff7ffdc038003
noncomputable def c1513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1513tl c1513tr
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1513t⟩
theorem c1513tl_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tl.values = true := by
  decide +kernel
theorem c1513tr_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tr.values = true := by
  decide +kernel
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1513tl c1513tr (by decide +kernel) c1513tl_closed c1513tr_closed
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 21068893357
noncomputable def c1514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03fc00cc0e3338c030cf40f10fc4cf000c00f033303fd
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1514t⟩
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514t.values = true := by
  decide +kernel
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 21068893377
noncomputable def c1515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0e33383fd303830e33300f100c00f033c03f1
noncomputable def c1515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccff0c300ff03fcc0cf03c00cc030c0c0c3
noncomputable def c1515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3) c1515tl c1515tr
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1515t⟩
theorem c1515tl_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tl.values = true := by
  decide +kernel
theorem c1515tr_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tr.values = true := by
  decide +kernel
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3) c1515tl c1515tr (by decide +kernel) c1515tl_closed c1515tr_closed
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 21068893477
noncomputable def c1516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff7cfc03c43f1f3c00fc00c00f033c0cfc
noncomputable def c1516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc03fc0fcc3fc00cc03303bc0e333bc03
noncomputable def c1516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1516tl c1516tr
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1516t⟩
theorem c1516tl_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516tl.values = true := by
  decide +kernel
theorem c1516tr_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516tr.values = true := by
  decide +kernel
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 1) c1516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1516tl c1516tr (by decide +kernel) c1516tl_closed c1516tr_closed
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 21068893577
noncomputable def c1517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3038ffc03c43f10fc0ff000c00f033c0cfc
noncomputable def c1517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff300c03f0f38fcec00f03f
noncomputable def c1517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c1517tl c1517tr
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1517t⟩
theorem c1517tl_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tl.values = true := by
  decide +kernel
theorem c1517tr_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tr.values = true := by
  decide +kernel
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c1517tl c1517tr (by decide +kernel) c1517tl_closed c1517tr_closed
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 21069221217
noncomputable def c1518tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00c7f0f0300c730f0000c000f00c3c0f0f0
noncomputable def c1518tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3f730fd3c3f7f03d003c403f13c0f430fd
noncomputable def c1518tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c1518tll c1518tlr
noncomputable def c1518tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00fc003f300fc30030c338c003cc00ff002fcff73002ccff4c3fdf0ff433fd3cff4300e
noncomputable def c1518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1518tl c1518tr
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c1518t⟩
theorem c1518tll_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518tll.values = true := by
  decide +kernel
theorem c1518tlr_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518tlr.values = true := by
  decide +kernel
theorem c1518tl_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c1518tll c1518tlr (by decide +kernel) c1518tll_closed c1518tlr_closed
theorem c1518tr_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518tr.values = true := by
  decide +kernel
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1518tl c1518tr (by decide +kernel) c1518tl_closed c1518tr_closed
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 21069381217
noncomputable def c1519tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1c03c4f0f0fc3c3f031f03c030f0000c000f0c03c330f0
noncomputable def c1519tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f430fdcc3f4f0fdfcfc4f03dc0fc7c3f13cfc7f03d
noncomputable def c1519tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1519tll c1519tlr
noncomputable def c1519trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0080002c000bc002ccff4f3fdc0ff7c3fd0cff7f3fd
noncomputable def c1519trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00fc003fc00fcc03f3000c30030c33b30cefc33b3003
noncomputable def c1519tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c1519trl c1519trr
noncomputable def c1519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1519tl c1519tr
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1519t⟩
theorem c1519tll_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tll.values = true := by
  decide +kernel
theorem c1519tlr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tlr.values = true := by
  decide +kernel
theorem c1519tl_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1519tll c1519tlr (by decide +kernel) c1519tll_closed c1519tlr_closed
theorem c1519trl_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519trl.values = true := by
  decide +kernel
theorem c1519trr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519trr.values = true := by
  decide +kernel
theorem c1519tr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c1519trl c1519trr (by decide +kernel) c1519trl_closed c1519trr_closed
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1519tl c1519tr (by decide +kernel) c1519tl_closed c1519tr_closed
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 21070021217
noncomputable def c1520tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc0f403f13c0f7f031000c000f00c3c000f1
noncomputable def c1520tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc3003000fc30ce00ff7f0020c038c003
noncomputable def c1520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1520tl c1520tr
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1520t⟩
theorem c1520tl_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tl.values = true := by
  decide +kernel
theorem c1520tr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tr.values = true := by
  decide +kernel
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1520tl c1520tr (by decide +kernel) c1520tl_closed c1520tr_closed
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 21070661217
noncomputable def c1521tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f403f13c0f7f03d0c3c3f031000c3f030003c000f1
noncomputable def c1521tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f3000c3003000fc300efc3f403fdfc0c830ce
noncomputable def c1521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1521tl c1521tr
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1521t⟩
theorem c1521tl_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521tl.values = true := by
  decide +kernel
theorem c1521tr_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521tr.values = true := by
  decide +kernel
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 2) c1521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1521tl c1521tr (by decide +kernel) c1521tl_closed c1521tr_closed
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 21070821217
noncomputable def c1522t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300fc3003000fc30cefc0c8300e3000c30fd00fc4f03dfc0c40030003c030f0003c403fd
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1522t⟩
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 2) c1522t.values = true := by
  decide +kernel
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 21070981217
noncomputable def c1523t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300fc3003000fc30cefc0c8300e3000c30fd00fc4f03dfc0c40030003c030f0003c403fd
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1523t⟩
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 2) c1523t.values = true := by
  decide +kernel
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 21071621217
noncomputable def c1524tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd00fc4f03dfc0f7f031000c000f00c3c000f1
noncomputable def c1524tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f3000c3003000fc300efc3f403fdfc0c830ce
noncomputable def c1524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1524tl c1524tr
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1524t⟩
theorem c1524tl_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524tl.values = true := by
  decide +kernel
theorem c1524tr_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524tr.values = true := by
  decide +kernel
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1524tl c1524tr (by decide +kernel) c1524tl_closed c1524tr_closed
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 21071781217
noncomputable def c1525tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fdfc3f7f03d00fc4f03d0c3f7f0f0fc0c430f0000c000f03c3c000f1
noncomputable def c1525tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc03ff00fc3003fc338c003000fc300e0c33bf3fd0cff4f3fdfc0c8f0ce
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1525t⟩
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525tl.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525tr.values = true := by
  decide +kernel
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
