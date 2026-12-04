import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c1417M : Machine 4 := unpackMachine4 392781337
noncomputable def c1417tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03300c3033c3000c303030c000c
noncomputable def c1417tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc7cf103c70f133c43f1
noncomputable def c1417tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1417tll c1417tlr
noncomputable def c1417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cfceff38cce303bc0ef33bffdcff4ffdf3f40fdc3f4cfd0ff4c32
noncomputable def c1417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1417tl c1417tr
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1417t⟩
theorem c1417tll_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tll.values = true := by
  decide +kernel
theorem c1417tlr_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tlr.values = true := by
  decide +kernel
theorem c1417tl_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1417tll c1417tlr (by decide +kernel) c1417tll_closed c1417tlr_closed
theorem c1417tr_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417tr.values = true := by
  decide +kernel
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 1) c1417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1417tl c1417tr (by decide +kernel) c1417tl_closed c1417tr_closed
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 392797337
noncomputable def c1418tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1475e25400061d789501580000a0400000032810001140ca04002a28ebb0000abc3aec00560114714000000006000005e281802b0a0022870056397876c
noncomputable def c1418tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xacdd1cbc4b2b37872f12cacde1d7946614e000100c0003af1403000a0001838002de2860e66e48a397759b92f0e5dd2b0a0000e08acdd1d7946
noncomputable def c1418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23147257249) c1418tl c1418tr
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x72f1875e8eb811475e2bc3914761cba39778a00040000), (unpackWindows 5 3 5 0x159b015856140028000), c1418t⟩
theorem c1418tl_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418tl.values = true := by
  decide +kernel
theorem c1418tr_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418tr.values = true := by
  decide +kernel
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23147257249) c1418tl c1418tr (by decide +kernel) c1418tl_closed c1418tr_closed
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 392677357
noncomputable def c1419tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f13c3c7c031003c430f10c033300c000c0c030f00c0c031
noncomputable def c1419tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c00ff00e0000f0003cc0c8300e00034c00df0034f00e
noncomputable def c1419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c1419tl c1419tr
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c1419t⟩
theorem c1419tl_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tl.values = true := by
  decide +kernel
theorem c1419tr_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419tr.values = true := by
  decide +kernel
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 2) c1419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c1419tl c1419tr (by decide +kernel) c1419tl_closed c1419tr_closed
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 392693357
noncomputable def c1420tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c40cf1cc030c031003c43330cccc33030000c0303000cc0300c
noncomputable def c1420tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc38f0030c03b300e0cc380ccd3333400cd00034c00d303373032
noncomputable def c1420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c1420tl c1420tr
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1420t⟩
theorem c1420tl_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420tl.values = true := by
  decide +kernel
theorem c1420tr_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420tr.values = true := by
  decide +kernel
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 2) c1420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c1420tl c1420tr (by decide +kernel) c1420tl_closed c1420tr_closed
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 392717357
noncomputable def c1421tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaadcb8eb5401540000a04aada1ceb542ab6e73ad50aadf1ceb542a8a0022c70002da5cb34000000006000005a4818000016962050aad810eb54
noncomputable def c1421tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x155c75a5b405572d2da10154875a5b405539d696d00012e5a45405522d2da10001240ca040004b102810154045a4540553ad2da1
noncomputable def c1421tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1421tll c1421tlr
noncomputable def c1421trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x72d2403000a8b4b0acaadf1d6aca2ab72e5ab2945380004032ab6045ab28aada1d6aca000a0001438002da4850e000b6961b08aadb9d6aca
noncomputable def c1421trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15bcb4b98d5bada5c75b015a8b4b98c056bad2e6356eae739d6d5baf1ce75b56ea0021d6d5ba810e75b56ea8739d6d5bacb8e75b
noncomputable def c1421tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732769323) c1421trl c1421trr
noncomputable def c1421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730815529858) c1421tl c1421tr
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x2d2e5a58972dc759ceb21d6022dcb49d6922d2971dc739ce721ce021d69200040000), (unpackWindows 5 3 5 0x155b015455140028000), c1421t⟩
theorem c1421tll_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tll.values = true := by
  decide +kernel
theorem c1421tlr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tlr.values = true := by
  decide +kernel
theorem c1421tl_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1421tll c1421tlr (by decide +kernel) c1421tll_closed c1421tlr_closed
theorem c1421trl_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421trl.values = true := by
  decide +kernel
theorem c1421trr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421trr.values = true := by
  decide +kernel
theorem c1421tr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732769323) c1421trl c1421trr (by decide +kernel) c1421trl_closed c1421trr_closed
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730815529858) c1421tl c1421tr (by decide +kernel) c1421tl_closed c1421tr_closed
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 392773357
noncomputable def c1422tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c403f1cc0333ff00c030c03103fc033f0ccfc030f0000c000f0cc3c03ff0
noncomputable def c1422tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fce3c00c30cecc0c8300e0cf38c3fd03ff4c0fd000f4c03d00ff4cffd
noncomputable def c1422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c1422tl c1422tr
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1422t⟩
theorem c1422tl_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422tl.values = true := by
  decide +kernel
theorem c1422tr_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422tr.values = true := by
  decide +kernel
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 2) c1422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c1422tl c1422tr (by decide +kernel) c1422tl_closed c1422tr_closed
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 392781357
noncomputable def c1423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f703d30f7ff1cfc4ff100f7cf1c3c4cf1c0c40303033c0c03c43f1
noncomputable def c1423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c033f3bfce3338c0ef03bccefff73fd3ff7cfdc3f4cfd0ff4c32
noncomputable def c1423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1423tl c1423tr
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1423t⟩
theorem c1423tl_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tl.values = true := by
  decide +kernel
theorem c1423tr_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tr.values = true := by
  decide +kernel
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1423tl c1423tr (by decide +kernel) c1423tl_closed c1423tr_closed
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 1672645397
noncomputable def c1424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc0ef00c00f03c70f100c0c0cc0c4c32
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1424t⟩
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 1) c1424t.values = true := by
  decide +kernel
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 2952645397
noncomputable def c1425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc03cc32303bc03c0c40f100c0c0c00c70f1
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1425t⟩
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 1) c1425t.values = true := by
  decide +kernel
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 5512645397
noncomputable def c1426tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f13c3c7c031003c430f10c033300c000c0c030f00c0c031
noncomputable def c1426tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf003cf0030003cc00ffc0380003cc0c8300e3c03b0003
noncomputable def c1426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c1426tl c1426tr
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c1426t⟩
theorem c1426tl_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426tl.values = true := by
  decide +kernel
theorem c1426tr_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426tr.values = true := by
  decide +kernel
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c1426tl c1426tr (by decide +kernel) c1426tl_closed c1426tr_closed
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 10632645397
noncomputable def c1427t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc00f3c00c000f0000f30320c0383003000c8c031003c4300c000c0000ccc0303032
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c1427t⟩
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 2) c1427t.values = true := by
  decide +kernel
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 11912645397
noncomputable def c1428t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc00f3c00c000f0c00c300e0000f3003003c7300c300c4c00c000c0000c0c0333032
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c1428t⟩
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 2) c1428t.values = true := by
  decide +kernel
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 15752645397
noncomputable def c1429t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ff03f30ffc03f0c8c0e00ff0f1f0c40f1c0c40303033c0c30c4c32
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1429t⟩
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429t.values = true := by
  decide +kernel
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 17032645397
noncomputable def c1430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcc0ef00c03f03c70f100c0c0cc0c4c32
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1430t⟩
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430t.values = true := by
  decide +kernel
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 18312645397
noncomputable def c1431t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03f3c00c003f0c00c300e0000f3003003c7300c300c4c00c000c0000c0c0333032
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c1431t⟩
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 2) c1431t.values = true := by
  decide +kernel
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 22152645397
noncomputable def c1432tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f1003c430f1cc3c4c031000c0300ccc033c031
noncomputable def c1432tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00fc003f300fff00ecc0c8300e3c038f003
noncomputable def c1432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c1432tl c1432tr
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c1432t⟩
theorem c1432tl_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tl.values = true := by
  decide +kernel
theorem c1432tr_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432tr.values = true := by
  decide +kernel
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 2) c1432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c1432tl c1432tr (by decide +kernel) c1432tl_closed c1432tr_closed
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 24712645397
noncomputable def c1433tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a8a0000e0800000032810000e40ca04055468eba12a8a0022470aabca389340000000060000051c8180000128d1c500550000281
noncomputable def c1433tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1551c4a37c002e251a2b55da894714d576e251c5300011a3900c0550112897000b4721438aabca346ba514e000100c002a251a2b
noncomputable def c1433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c1433tl c1433tr
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x251c4a348e24044b128a2518d1d47200040000), (unpackWindows 5 3 5 0x1557015455140028000), c1433t⟩
theorem c1433tl_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433tl.values = true := by
  decide +kernel
theorem c1433tr_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433tr.values = true := by
  decide +kernel
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 2) c1433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c1433tl c1433tr (by decide +kernel) c1433tl_closed c1433tr_closed
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 392693437
noncomputable def c1434tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x61720003a80acb8008c9cbb2e002327005603ae894000000006000003b7218000012dc8600ac28008c9c
noncomputable def c1434tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbb2eadcb6c0002ab72db02b2eadcb6c0acbf6aedb02b2e002b6c2ecb800adb0000bdabb6c2ecbf6aedb0
noncomputable def c1434tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1751407136416) c1434tlll c1434tllr
noncomputable def c1434tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1580eba370ac8801dab8bb220076ae0acbcb72db02b2eedcb6c2ecbbb72db0000b2dcb6c2ecbcb72db0
noncomputable def c1434tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1580ed5d159760000ba965d80ed6ee400055db91501580000a0400000032810001b90ca040006e5b915
noncomputable def c1434tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1749666162908) c1434tlrl c1434tlrr
noncomputable def c1434tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733425072) c1434tll c1434tlr
noncomputable def c1434trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x65d8056e5759766e5bbc90158056e57597655dbbc90158056ef25976015bbc90159576ef240566e5bbc9
noncomputable def c1434trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2b0a0000e0aecb801d76565d800015d4ac2801d76565d9576e5740566e5b95d65d9b96e574acb801d765
noncomputable def c1434trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23175477597) c1434trll c1434trlr
noncomputable def c1434trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2b2fdab99b8acb800a66ebb2e00299b8002cb7260e000a0001838002ab7260e000aedc983aecb801d656
noncomputable def c1434trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x65ce000100eecbcb7266e614e000100eecbbb7266e2b2eadc99baecbab7266e2b2eedc99b8acbcb7266e
noncomputable def c1434trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3215846991470) c1434trrl c1434trrr
noncomputable def c1434tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3215722546050) c1434trl c1434trr
noncomputable def c1434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1749666191173) c1434tl c1434tr
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x7772dd5db02b60ed65b93b7256e5dab80050000), (unpackWindows 7 3 5 0x1765cacbb2ec015856140028000), c1434t⟩
theorem c1434tlll_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tlll.values = true := by
  decide +kernel
theorem c1434tllr_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tllr.values = true := by
  decide +kernel
theorem c1434tll_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1751407136416) c1434tlll c1434tllr (by decide +kernel) c1434tlll_closed c1434tllr_closed
theorem c1434tlrl_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tlrl.values = true := by
  decide +kernel
theorem c1434tlrr_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tlrr.values = true := by
  decide +kernel
theorem c1434tlr_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1749666162908) c1434tlrl c1434tlrr (by decide +kernel) c1434tlrl_closed c1434tlrr_closed
theorem c1434tl_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733425072) c1434tll c1434tlr (by decide +kernel) c1434tll_closed c1434tlr_closed
theorem c1434trll_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434trll.values = true := by
  decide +kernel
theorem c1434trlr_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434trlr.values = true := by
  decide +kernel
theorem c1434trl_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23175477597) c1434trll c1434trlr (by decide +kernel) c1434trll_closed c1434trlr_closed
theorem c1434trrl_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434trrl.values = true := by
  decide +kernel
theorem c1434trrr_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434trrr.values = true := by
  decide +kernel
theorem c1434trr_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3215846991470) c1434trrl c1434trrr (by decide +kernel) c1434trrl_closed c1434trrr_closed
theorem c1434tr_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3215722546050) c1434trl c1434trr (by decide +kernel) c1434trl_closed c1434trr_closed
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 2) c1434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1749666191173) c1434tl c1434tr (by decide +kernel) c1434tl_closed c1434tr_closed
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 392701437
noncomputable def c1435tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x16b966732005a8019cc82dea006732005ab32ccc8016f9ccab1005a832ccc8016b9cb332005bb332ac4016e0ccab10002b332ac4000b964ab1000000001802a8a0022a7145a8000ca0000a0ccab10002e732ac4
noncomputable def c1435tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2e58eba900019cb1c54000658e71501540cb1c54000658e2810000c738a04000332c71501540000a0405ae739cc82deb9ce732005ab339cc8016a0ce7320b7a8339cc82deacce73200000003281
noncomputable def c1435tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 788904123592) c1435tll c1435tlr
noncomputable def c1435trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2e72c8ba000accb22e805bb32c8ba000a0cb22e8aa28000382000a000143805b832c8ba016f9ce595405bb339655000b9ce595405b8339655000b96659540028339655000acce5954002e72c75d
noncomputable def c1435trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x58e72c93b01620cb24ec058b32c93b01639ce64cc058b3399332de2cce64ccb78e73993301620ce64cc058e5999332de396664cc0588019933000b963a2e945380004032de200664ccb788339933
noncomputable def c1435tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24670030010) c1435trl c1435trr
noncomputable def c1435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730815632981) c1435tl c1435tr
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x339cb3390673966400ce58ece58ccb01960000), (unpackWindows 5 3 5 0xb7015455140028000), c1435t⟩
theorem c1435tll_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435tll.values = true := by
  decide +kernel
theorem c1435tlr_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435tlr.values = true := by
  decide +kernel
theorem c1435tl_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 788904123592) c1435tll c1435tlr (by decide +kernel) c1435tll_closed c1435tlr_closed
theorem c1435trl_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435trl.values = true := by
  decide +kernel
theorem c1435trr_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435trr.values = true := by
  decide +kernel
theorem c1435tr_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24670030010) c1435trl c1435trr (by decide +kernel) c1435trl_closed c1435trr_closed
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 2) c1435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730815632981) c1435tl c1435tr (by decide +kernel) c1435tl_closed c1435tr_closed
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 392709437
noncomputable def c1436t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc3bc0330c8c0e0c380f1c3c4c3c00c3c30c0c4ccd
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1436t⟩
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436t.values = true := by
  decide +kernel
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 392773437
noncomputable def c1437tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffcf3f03fccff3c3c00c3c3030f0cfc
noncomputable def c1437tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc323038cfdc0c40f1c3c7cfd
noncomputable def c1437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1437tl c1437tr
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1437t⟩
theorem c1437tl_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tl.values = true := by
  decide +kernel
theorem c1437tr_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tr.values = true := by
  decide +kernel
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1437tl c1437tr (by decide +kernel) c1437tl_closed c1437tr_closed
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
noncomputable def c1438M : Machine 4 := unpackMachine4 392781437
noncomputable def c1438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc703dcfc7cf10fc4ff1c3c703103c4c3c00c3c30f0f0cf1
noncomputable def c1438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff3bc03f33bc0e3338fce30c8ffdfff43fd33f7cfdcff4c0e
noncomputable def c1438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1438tl c1438tr
noncomputable def c1438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1438t⟩
theorem c1438tl_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438tl.values = true := by
  decide +kernel
theorem c1438tr_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438tr.values = true := by
  decide +kernel
theorem c1438t_closed : every (GhostNGram.checkLocal c1438M c1438S 1) c1438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1438tl c1438tr (by decide +kernel) c1438tl_closed c1438tr_closed
noncomputable def c1438 : VerifiedNonhalting4 := ⟨c1438M,
  GhostNGram.check_neverHalts c1438M c1438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1438t_closed)⟩
noncomputable def c1439M : Machine 4 := unpackMachine4 392653537
noncomputable def c1439tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3c3fc3ff000f03f000c00f0c3c33f0
noncomputable def c1439tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3031cff0ffcfff3cfc03f30fc33f03fc
noncomputable def c1439tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1439tll c1439tlr
noncomputable def c1439trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cdc0370cd0f34ff1c3c43f1cfc7ff1
noncomputable def c1439trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cfceff38cceff34c32303bcce
noncomputable def c1439tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1439trl c1439trr
noncomputable def c1439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1439tl c1439tr
noncomputable def c1439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1439t⟩
theorem c1439tll_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tll.values = true := by
  decide +kernel
theorem c1439tlr_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tlr.values = true := by
  decide +kernel
theorem c1439tl_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1439tll c1439tlr (by decide +kernel) c1439tll_closed c1439tlr_closed
theorem c1439trl_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439trl.values = true := by
  decide +kernel
theorem c1439trr_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439trr.values = true := by
  decide +kernel
theorem c1439tr_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1439trl c1439trr (by decide +kernel) c1439trl_closed c1439trr_closed
theorem c1439t_closed : every (GhostNGram.checkLocal c1439M c1439S 1) c1439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1439tl c1439tr (by decide +kernel) c1439tl_closed c1439tr_closed
noncomputable def c1439 : VerifiedNonhalting4 := ⟨c1439M,
  GhostNGram.check_neverHalts c1439M c1439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1439t_closed)⟩
noncomputable def c1440M : Machine 4 := unpackMachine4 392661537
noncomputable def c1440tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fc30f3c3c03f0ff000c03f0cfc3ff0
noncomputable def c1440tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4ffcf3f03fccff3ffc
noncomputable def c1440tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1440tll c1440tlr
noncomputable def c1440trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd03370cd0f3400dcfc4ff1ffc700d
noncomputable def c1440trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cfceff38cceff34c32303bcce
noncomputable def c1440tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1440trl c1440trr
noncomputable def c1440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1440tl c1440tr
noncomputable def c1440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1440t⟩
theorem c1440tll_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tll.values = true := by
  decide +kernel
theorem c1440tlr_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tlr.values = true := by
  decide +kernel
theorem c1440tl_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1440tll c1440tlr (by decide +kernel) c1440tll_closed c1440tlr_closed
theorem c1440trl_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440trl.values = true := by
  decide +kernel
theorem c1440trr_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440trr.values = true := by
  decide +kernel
theorem c1440tr_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1440trl c1440trr (by decide +kernel) c1440trl_closed c1440trr_closed
theorem c1440t_closed : every (GhostNGram.checkLocal c1440M c1440S 1) c1440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1440tl c1440tr (by decide +kernel) c1440tl_closed c1440tr_closed
noncomputable def c1440 : VerifiedNonhalting4 := ⟨c1440M,
  GhostNGram.check_neverHalts c1440M c1440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1440t_closed)⟩
noncomputable def c1441M : Machine 4 := unpackMachine4 392669537
noncomputable def c1441tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f0c3c3fc3ff000f3cf00fc30f000c00f033c33f0
noncomputable def c1441tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1fff0031c0c43fccff0cfc03f30fcf3f0ffc
noncomputable def c1441tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c1441tll c1441tlr
noncomputable def c1441trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff340320f373cd3f3700d0337ff1cfc4ff100370cd
noncomputable def c1441trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc03cf38fceff38ccef3380ce0038c0ec3383ce
noncomputable def c1441tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1441trl c1441trr
noncomputable def c1441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1441tl c1441tr
noncomputable def c1441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1441t⟩
theorem c1441tll_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tll.values = true := by
  decide +kernel
theorem c1441tlr_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tlr.values = true := by
  decide +kernel
theorem c1441tl_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c1441tll c1441tlr (by decide +kernel) c1441tll_closed c1441tlr_closed
theorem c1441trl_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441trl.values = true := by
  decide +kernel
theorem c1441trr_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441trr.values = true := by
  decide +kernel
theorem c1441tr_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1441trl c1441trr (by decide +kernel) c1441trl_closed c1441trr_closed
theorem c1441t_closed : every (GhostNGram.checkLocal c1441M c1441S 1) c1441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1441tl c1441tr (by decide +kernel) c1441tl_closed c1441tr_closed
noncomputable def c1441 : VerifiedNonhalting4 := ⟨c1441M,
  GhostNGram.check_neverHalts c1441M c1441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1441t_closed)⟩
noncomputable def c1442M : Machine 4 := unpackMachine4 392693537
noncomputable def c1442tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2aaac732ca8000b1ccb2a0aaac732ca82aaacccb2a0002a2f1ca8000acccb2a2aaab332ca82aaa8bb32a0aa28008b9cabb60022e700004b321800000000060000047321800154045e252aaaa2ecca8
noncomputable def c1442tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5554045d9140555d99ac9555c00036840005e39915000199664555550117ab10000000ca0555701178ec01540000a04aaaa2f1cb82aab2ccb2a2aaacb32ca8aaaa8bc72e00006643281
noncomputable def c1442tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 749939880) c1442tll c1442tlr
noncomputable def c1442trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa0001438002b33250e2a8a0000e08055665995555559966556aed8000382015578e65540555d99955555576665540556659ac9015578e6b255555e39ac955559966b255555e39955
noncomputable def c1442trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x514e000100ddb380004032aab2cc9598aaac732566aaab1cc959aaaacb325662aaaccc9598aaaa2f1566aaaa8bc5598aaaa2ec566000b2cc943aaaa800875eaaaa8bb159aaaab332566
noncomputable def c1442tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745743630) c1442trl c1442trr
noncomputable def c1442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1466024172233) c1442tl c1442tr
noncomputable def c1442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19966f1cdd99022f2cca399333245e28bb00040000), (unpackWindows 9 3 5 0x55dbaaaa55555572aaa015455140028000), c1442t⟩
theorem c1442tll_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442tll.values = true := by
  decide +kernel
theorem c1442tlr_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442tlr.values = true := by
  decide +kernel
theorem c1442tl_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 749939880) c1442tll c1442tlr (by decide +kernel) c1442tll_closed c1442tlr_closed
theorem c1442trl_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442trl.values = true := by
  decide +kernel
theorem c1442trr_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442trr.values = true := by
  decide +kernel
theorem c1442tr_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745743630) c1442trl c1442trr (by decide +kernel) c1442trl_closed c1442trr_closed
theorem c1442t_closed : every (GhostNGram.checkLocal c1442M c1442S 2) c1442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1466024172233) c1442tl c1442tr (by decide +kernel) c1442tl_closed c1442tr_closed
noncomputable def c1442 : VerifiedNonhalting4 := ⟨c1442M,
  GhostNGram.check_neverHalts c1442M c1442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1442t_closed)⟩
noncomputable def c1443M : Machine 4 := unpackMachine4 392709537
noncomputable def c1443tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2de52ae4000a8acab90002ca52ae40000fbcaa70002a2afba8000b594ab900004a5579400015955e500005e55180000000006000004aaf18001540455e50aa28008a9c
noncomputable def c1443tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x555e5265501548ac99540554a52655015559558f40555e5563d0155594995400055f7815015404558f400055e328101540000a04000000328100012a8ca040554a5563d
noncomputable def c1443tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 749415140) c1443tll c1443tlr
noncomputable def c1443trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2de4ccaa000a8ab32a8002ca4ccaa000b5955438002de5550e000b59332a8002a2af50e000b2abd4380003ef03820154fbc9954aa28000382000a0001438002ca5550e
noncomputable def c1443trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x17379564cc003d5f7943017204564cc05cca55933017359564cc05ca2b293301732aca4cc05cd652933514e000100c05cca529330173794a4cc05cbef2933
noncomputable def c1443tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 749391018) c1443trl c1443trr
noncomputable def c1443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22895339093) c1443tl c1443tr
noncomputable def c1443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x157def2ad65594aa0455f794ab24565794ab294a52955e8abc0040000), (unpackWindows 4 3 5 0x15455140028000), c1443t⟩
theorem c1443tll_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443tll.values = true := by
  decide +kernel
theorem c1443tlr_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443tlr.values = true := by
  decide +kernel
theorem c1443tl_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 749415140) c1443tll c1443tlr (by decide +kernel) c1443tll_closed c1443tlr_closed
theorem c1443trl_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443trl.values = true := by
  decide +kernel
theorem c1443trr_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443trr.values = true := by
  decide +kernel
theorem c1443tr_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 749391018) c1443trl c1443trr (by decide +kernel) c1443trl_closed c1443trr_closed
theorem c1443t_closed : every (GhostNGram.checkLocal c1443M c1443S 2) c1443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22895339093) c1443tl c1443tr (by decide +kernel) c1443tl_closed c1443tr_closed
noncomputable def c1443 : VerifiedNonhalting4 := ⟨c1443M,
  GhostNGram.check_neverHalts c1443M c1443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1443t_closed)⟩
noncomputable def c1444M : Machine 4 := unpackMachine4 392733537
noncomputable def c1444tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcffc0c3cf0f33f000c0c300fc0ff0
noncomputable def c1444tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ffcc0c73fc33f3cfc0ff0ffc
noncomputable def c1444tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1444tll c1444tlr
noncomputable def c1444trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff7ff10fc73f13fc703d
noncomputable def c1444trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cfceff38ccefff4c32303bcce
noncomputable def c1444tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1444trl c1444trr
noncomputable def c1444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1444tl c1444tr
noncomputable def c1444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1444t⟩
theorem c1444tll_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tll.values = true := by
  decide +kernel
theorem c1444tlr_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tlr.values = true := by
  decide +kernel
theorem c1444tl_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1444tll c1444tlr (by decide +kernel) c1444tll_closed c1444tlr_closed
theorem c1444trl_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444trl.values = true := by
  decide +kernel
theorem c1444trr_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444trr.values = true := by
  decide +kernel
theorem c1444tr_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1444trl c1444trr (by decide +kernel) c1444trl_closed c1444trr_closed
theorem c1444t_closed : every (GhostNGram.checkLocal c1444M c1444S 1) c1444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1444tl c1444tr (by decide +kernel) c1444tl_closed c1444tr_closed
noncomputable def c1444 : VerifiedNonhalting4 := ⟨c1444M,
  GhostNGram.check_neverHalts c1444M c1444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1444t_closed)⟩
noncomputable def c1445M : Machine 4 := unpackMachine4 392741537
noncomputable def c1445tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3c03f30fc3fc3ff000c03f0cfc0c3c
noncomputable def c1445tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7c3103c70f1fff30310ff33fc3ff0c31
noncomputable def c1445tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1445tll c1445tlr
noncomputable def c1445trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff4cfdf3f43fd30f7c3d3fc7ff1c0f70fd
noncomputable def c1445trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f338fceff38c0efff4c32f0c8cce
noncomputable def c1445tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1445trl c1445trr
noncomputable def c1445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1445tl c1445tr
noncomputable def c1445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1445t⟩
theorem c1445tll_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tll.values = true := by
  decide +kernel
theorem c1445tlr_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tlr.values = true := by
  decide +kernel
theorem c1445tl_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1445tll c1445tlr (by decide +kernel) c1445tll_closed c1445tlr_closed
theorem c1445trl_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445trl.values = true := by
  decide +kernel
theorem c1445trr_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445trr.values = true := by
  decide +kernel
theorem c1445tr_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1445trl c1445trr (by decide +kernel) c1445trl_closed c1445trr_closed
theorem c1445t_closed : every (GhostNGram.checkLocal c1445M c1445S 1) c1445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1445tl c1445tr (by decide +kernel) c1445tl_closed c1445tr_closed
noncomputable def c1445 : VerifiedNonhalting4 := ⟨c1445M,
  GhostNGram.check_neverHalts c1445M c1445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1445t_closed)⟩
noncomputable def c1446M : Machine 4 := unpackMachine4 392749537
noncomputable def c1446tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3cf0f0ff000c03f0cfc3ff0
noncomputable def c1446tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ffcc0c73fc33f3cfc0ff0ffc
noncomputable def c1446tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c1446tll c1446tlr
noncomputable def c1446trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff7ff10fc73f13fc703d
noncomputable def c1446trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cfceff38ccefff4c32303bcce
noncomputable def c1446tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1446trl c1446trr
noncomputable def c1446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1446tl c1446tr
noncomputable def c1446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1446t⟩
theorem c1446tll_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tll.values = true := by
  decide +kernel
theorem c1446tlr_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tlr.values = true := by
  decide +kernel
theorem c1446tl_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c1446tll c1446tlr (by decide +kernel) c1446tll_closed c1446tlr_closed
theorem c1446trl_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446trl.values = true := by
  decide +kernel
theorem c1446trr_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446trr.values = true := by
  decide +kernel
theorem c1446tr_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1446trl c1446trr (by decide +kernel) c1446trl_closed c1446trr_closed
theorem c1446t_closed : every (GhostNGram.checkLocal c1446M c1446S 1) c1446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1446tl c1446tr (by decide +kernel) c1446tl_closed c1446tr_closed
noncomputable def c1446 : VerifiedNonhalting4 := ⟨c1446M,
  GhostNGram.check_neverHalts c1446M c1446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1446t_closed)⟩
noncomputable def c1447M : Machine 4 := unpackMachine4 392773537
noncomputable def c1447tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3fc3ff030f03f000c0cf0f3c33f0
noncomputable def c1447tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c4ffcfff03fcc3f0cfcf3f33fc
noncomputable def c1447tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c1447tll c1447tlr
noncomputable def c1447trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fdc0f70fd0ff4ff1c3c43f1cfc7ff1
noncomputable def c1447trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cfceff38ccefff4c32303bcce
noncomputable def c1447tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1447trl c1447trr
noncomputable def c1447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1447tl c1447tr
noncomputable def c1447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1447t⟩
theorem c1447tll_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tll.values = true := by
  decide +kernel
theorem c1447tlr_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tlr.values = true := by
  decide +kernel
theorem c1447tl_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c1447tll c1447tlr (by decide +kernel) c1447tll_closed c1447tlr_closed
theorem c1447trl_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447trl.values = true := by
  decide +kernel
theorem c1447trr_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447trr.values = true := by
  decide +kernel
theorem c1447tr_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1447trl c1447trr (by decide +kernel) c1447trl_closed c1447trr_closed
theorem c1447t_closed : every (GhostNGram.checkLocal c1447M c1447S 1) c1447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1447tl c1447tr (by decide +kernel) c1447tl_closed c1447tr_closed
noncomputable def c1447 : VerifiedNonhalting4 := ⟨c1447M,
  GhostNGram.check_neverHalts c1447M c1447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1447t_closed)⟩
noncomputable def c1448M : Machine 4 := unpackMachine4 392781537
noncomputable def c1448tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fc30f3c3c03f0ff000c03f0cfc3ff0
noncomputable def c1448tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c4ffcf3f03fccff3ffc
noncomputable def c1448tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1448tll c1448tlr
noncomputable def c1448trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3f43fdcff7ff10fc73f13fc703d
noncomputable def c1448trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cfceff38cce30c8c0ef03bcce
noncomputable def c1448tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1448trl c1448trr
noncomputable def c1448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1448tl c1448tr
noncomputable def c1448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1448t⟩
theorem c1448tll_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tll.values = true := by
  decide +kernel
theorem c1448tlr_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tlr.values = true := by
  decide +kernel
theorem c1448tl_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1448tll c1448tlr (by decide +kernel) c1448tll_closed c1448tlr_closed
theorem c1448trl_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448trl.values = true := by
  decide +kernel
theorem c1448trr_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448trr.values = true := by
  decide +kernel
theorem c1448tr_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1448trl c1448trr (by decide +kernel) c1448trl_closed c1448trr_closed
theorem c1448t_closed : every (GhostNGram.checkLocal c1448M c1448S 1) c1448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1448tl c1448tr (by decide +kernel) c1448tl_closed c1448tr_closed
noncomputable def c1448 : VerifiedNonhalting4 := ⟨c1448M,
  GhostNGram.check_neverHalts c1448M c1448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1448t_closed)⟩
noncomputable def c1449M : Machine 4 := unpackMachine4 392797537
noncomputable def c1449tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf0cf3c00cf0303ccc0f0c33c0cfc33cf000fc00cf0000c00f300f3c333f0
noncomputable def c1449tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33cf4c0fd300f40ff133fc4c33d00fc40cf1333c400f1303f0c031303c4c3f1
noncomputable def c1449tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c1449tll c1449tlr
noncomputable def c1449trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3383ccecfc3b330e0fc3830cecc03b30320c0380ffd00ff4c3fd33ff4330e
noncomputable def c1449trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff0f3fc3ccf0f3cc30cf0c0fc3cc30cf0030c30c3fce0cf3b33cecff383cc3
noncomputable def c1449tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212174) c1449trl c1449trr
noncomputable def c1449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c1449tl c1449tr
noncomputable def c1449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c1449t⟩
theorem c1449tll_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449tll.values = true := by
  decide +kernel
theorem c1449tlr_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449tlr.values = true := by
  decide +kernel
theorem c1449tl_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c1449tll c1449tlr (by decide +kernel) c1449tll_closed c1449tlr_closed
theorem c1449trl_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449trl.values = true := by
  decide +kernel
theorem c1449trr_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449trr.values = true := by
  decide +kernel
theorem c1449tr_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212174) c1449trl c1449trr (by decide +kernel) c1449trl_closed c1449trr_closed
theorem c1449t_closed : every (GhostNGram.checkLocal c1449M c1449S 2) c1449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c1449tl c1449tr (by decide +kernel) c1449tl_closed c1449tr_closed
noncomputable def c1449 : VerifiedNonhalting4 := ⟨c1449M,
  GhostNGram.check_neverHalts c1449M c1449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1449t_closed)⟩
noncomputable def c1450M : Machine 4 := unpackMachine4 392693557
noncomputable def c1450tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c4c031003c4c0f1cccc0303c000c003300ccc3303c
noncomputable def c1450tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c00f300e0cc3b330e33337303200334c0cd03334300e
noncomputable def c1450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c1450tl c1450tr
noncomputable def c1450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1450t⟩
theorem c1450tl_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450tl.values = true := by
  decide +kernel
theorem c1450tr_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450tr.values = true := by
  decide +kernel
theorem c1450t_closed : every (GhostNGram.checkLocal c1450M c1450S 2) c1450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c1450tl c1450tr (by decide +kernel) c1450tl_closed c1450tr_closed
noncomputable def c1450 : VerifiedNonhalting4 := ⟨c1450M,
  GhostNGram.check_neverHalts c1450M c1450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1450t_closed)⟩
noncomputable def c1451M : Machine 4 := unpackMachine4 392709557
noncomputable def c1451tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303340ccd333c4c0f1033c400cd300c4333ccccf3303c000c0303c00cf000f1
noncomputable def c1451tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc33f30c30c3ccc38f0033c30c300ecc0383332cc0c80332cccc8330e
noncomputable def c1451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1451tl c1451tr
noncomputable def c1451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1451t⟩
theorem c1451tl_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451tl.values = true := by
  decide +kernel
theorem c1451tr_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451tr.values = true := by
  decide +kernel
theorem c1451t_closed : every (GhostNGram.checkLocal c1451M c1451S 2) c1451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1451tl c1451tr (by decide +kernel) c1451tl_closed c1451tr_closed
noncomputable def c1451 : VerifiedNonhalting4 := ⟨c1451M,
  GhostNGram.check_neverHalts c1451M c1451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1451t_closed)⟩
noncomputable def c1452M : Machine 4 := unpackMachine4 392773557
noncomputable def c1452tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3fc3ff030f03f000c0cf0f3c33f0
noncomputable def c1452tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7031cff0ffcfff00f1
noncomputable def c1452tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c1452tll c1452tlr
noncomputable def c1452trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff7cfd0ff70fdffc703d03f4cfd
noncomputable def c1452trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cfceff38ccefff4c32303bcce
noncomputable def c1452tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1452trl c1452trr
noncomputable def c1452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1452tl c1452tr
noncomputable def c1452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1452t⟩
theorem c1452tll_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tll.values = true := by
  decide +kernel
theorem c1452tlr_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tlr.values = true := by
  decide +kernel
theorem c1452tl_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c1452tll c1452tlr (by decide +kernel) c1452tll_closed c1452tlr_closed
theorem c1452trl_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452trl.values = true := by
  decide +kernel
theorem c1452trr_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452trr.values = true := by
  decide +kernel
theorem c1452tr_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1452trl c1452trr (by decide +kernel) c1452trl_closed c1452trr_closed
theorem c1452t_closed : every (GhostNGram.checkLocal c1452M c1452S 1) c1452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1452tl c1452tr (by decide +kernel) c1452tl_closed c1452tr_closed
noncomputable def c1452 : VerifiedNonhalting4 := ⟨c1452M,
  GhostNGram.check_neverHalts c1452M c1452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1452t_closed)⟩
noncomputable def c1453M : Machine 4 := unpackMachine4 392781557
noncomputable def c1453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f40fd3fc43f1cfc7ff133c40f1c3c7c3c00c0c3cc0c7cf1
noncomputable def c1453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff3bc03f33bc0e3338fce30c8ffdfff43fd33f7cfdcff4c0e
noncomputable def c1453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1453tl c1453tr
noncomputable def c1453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1453t⟩
theorem c1453tl_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tl.values = true := by
  decide +kernel
theorem c1453tr_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453tr.values = true := by
  decide +kernel
theorem c1453t_closed : every (GhostNGram.checkLocal c1453M c1453S 1) c1453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1453tl c1453tr (by decide +kernel) c1453tl_closed c1453tr_closed
noncomputable def c1453 : VerifiedNonhalting4 := ⟨c1453M,
  GhostNGram.check_neverHalts c1453M c1453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1453t_closed)⟩
noncomputable def c1454M : Machine 4 := unpackMachine4 392797557
noncomputable def c1454tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1540000a040000003281015d79ea3d0b975e7a8f4ce5d79ea3d005721ba8f42e5c86ea3d0aa28008b9c000000006000005e7a894ed3a0022e7339721ba8f4
noncomputable def c1454tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x77680021b74b97010dee901733d472e4b9ccf51cb9ce733d472e4b9cb751cb9ce72dd472e4002b751cb90154045e655dda0000ea10172dd472e4002cf51cb9
noncomputable def c1454tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 83169921) c1454tll c1454tlr
noncomputable def c1454trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xce7286e9d18002de7a746cbba00228d805ca1ba7462e7286e9d18aa28000382ed3a0000e0b39722f3ee9015c8bcfba4b9722f3ee97768045e7d4002800050e
noncomputable def c1454trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaeea2f3d53cbba8bcf54c002a2f3d2b2bba043754f2ee810dd53cbba045e93945380004032e7379e9d1b39cde7a7462bba045e93a9d38000403
noncomputable def c1454tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24929347398) c1454trl c1454trr
noncomputable def c1454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3545228173033) c1454tl c1454tr
noncomputable def c1454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x179e90dd011745e604340040000), (unpackWindows 14 3 5 0x3b4ee5dd2bbb9ce4b9c80b977699cb8b9700ae015455140028000), c1454t⟩
theorem c1454tll_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454tll.values = true := by
  decide +kernel
theorem c1454tlr_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454tlr.values = true := by
  decide +kernel
theorem c1454tl_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 83169921) c1454tll c1454tlr (by decide +kernel) c1454tll_closed c1454tlr_closed
theorem c1454trl_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454trl.values = true := by
  decide +kernel
theorem c1454trr_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454trr.values = true := by
  decide +kernel
theorem c1454tr_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24929347398) c1454trl c1454trr (by decide +kernel) c1454trl_closed c1454trr_closed
theorem c1454t_closed : every (GhostNGram.checkLocal c1454M c1454S 2) c1454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3545228173033) c1454tl c1454tr (by decide +kernel) c1454tl_closed c1454tr_closed
noncomputable def c1454 : VerifiedNonhalting4 := ⟨c1454M,
  GhostNGram.check_neverHalts c1454M c1454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1454t_closed)⟩
noncomputable def c1455M : Machine 4 := unpackMachine4 392653577
noncomputable def c1455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cef00cc3230380ce03c70f100c0c3cc0c400d
noncomputable def c1455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1455t⟩
theorem c1455t_closed : every (GhostNGram.checkLocal c1455M c1455S 1) c1455t.values = true := by
  decide +kernel
noncomputable def c1455 : VerifiedNonhalting4 := ⟨c1455M,
  GhostNGram.check_neverHalts c1455M c1455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1455t_closed)⟩
noncomputable def c1456M : Machine 4 := unpackMachine4 392661577
noncomputable def c1456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33bc0330c8c0e03380f1c3c403100c0c3cc0c400d
noncomputable def c1456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1456t⟩
theorem c1456t_closed : every (GhostNGram.checkLocal c1456M c1456S 1) c1456t.values = true := by
  decide +kernel
noncomputable def c1456 : VerifiedNonhalting4 := ⟨c1456M,
  GhostNGram.check_neverHalts c1456M c1456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1456t_closed)⟩
noncomputable def c1457M : Machine 4 := unpackMachine4 392677577
noncomputable def c1457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x370f133c7cf1f0f303100c303030f00f1
noncomputable def c1457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03333bcce000c0ce30c8c0ef03b0ce
noncomputable def c1457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c1457tl c1457tr
noncomputable def c1457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1457t⟩
theorem c1457tl_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tl.values = true := by
  decide +kernel
theorem c1457tr_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457tr.values = true := by
  decide +kernel
theorem c1457t_closed : every (GhostNGram.checkLocal c1457M c1457S 1) c1457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c1457tl c1457tr (by decide +kernel) c1457tl_closed c1457tr_closed
noncomputable def c1457 : VerifiedNonhalting4 := ⟨c1457M,
  GhostNGram.check_neverHalts c1457M c1457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1457t_closed)⟩
noncomputable def c1458M : Machine 4 := unpackMachine4 392693577
noncomputable def c1458tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f13c3c7c031003c430f10c0f3303c000c0c030f00c0c031
noncomputable def c1458tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c00c00ce3033bc0ce0c038f00e00037000dcc0cbf00e
noncomputable def c1458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c1458tl c1458tr
noncomputable def c1458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c1458t⟩
theorem c1458tl_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458tl.values = true := by
  decide +kernel
theorem c1458tr_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458tr.values = true := by
  decide +kernel
theorem c1458t_closed : every (GhostNGram.checkLocal c1458M c1458S 2) c1458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c1458tl c1458tr (by decide +kernel) c1458tl_closed c1458tr_closed
noncomputable def c1458 : VerifiedNonhalting4 := ⟨c1458M,
  GhostNGram.check_neverHalts c1458M c1458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1458t_closed)⟩
noncomputable def c1459M : Machine 4 := unpackMachine4 392701577
noncomputable def c1459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33bc0330c8c0e03380f1c3c403100c0c3cc0c400d
noncomputable def c1459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1459t⟩
theorem c1459t_closed : every (GhostNGram.checkLocal c1459M c1459S 1) c1459t.values = true := by
  decide +kernel
noncomputable def c1459 : VerifiedNonhalting4 := ⟨c1459M,
  GhostNGram.check_neverHalts c1459M c1459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1459t_closed)⟩
noncomputable def c1460M : Machine 4 := unpackMachine4 392733577
noncomputable def c1460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33bc03303b0fd30c80ce00f40f1c3c4c3c00c0c30c0c40fd
noncomputable def c1460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1460t⟩
theorem c1460t_closed : every (GhostNGram.checkLocal c1460M c1460S 1) c1460t.values = true := by
  decide +kernel
noncomputable def c1460 : VerifiedNonhalting4 := ⟨c1460M,
  GhostNGram.check_neverHalts c1460M c1460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1460t_closed)⟩
noncomputable def c1461M : Machine 4 := unpackMachine4 392741577
noncomputable def c1461tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf40f1c3c703100c0c3cf0f0c31
noncomputable def c1461tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cccef3380ce30cbc32303b0ce
noncomputable def c1461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1461tl c1461tr
noncomputable def c1461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1461t⟩
theorem c1461tl_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461tl.values = true := by
  decide +kernel
theorem c1461tr_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461tr.values = true := by
  decide +kernel
theorem c1461t_closed : every (GhostNGram.checkLocal c1461M c1461S 1) c1461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1461tl c1461tr (by decide +kernel) c1461tl_closed c1461tr_closed
noncomputable def c1461 : VerifiedNonhalting4 := ⟨c1461M,
  GhostNGram.check_neverHalts c1461M c1461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1461t_closed)⟩
noncomputable def c1462M : Machine 4 := unpackMachine4 392749577
noncomputable def c1462t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cef00cc3230380ce03c70f100c0c3cc0c403d
noncomputable def c1462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1462t⟩
theorem c1462t_closed : every (GhostNGram.checkLocal c1462M c1462S 1) c1462t.values = true := by
  decide +kernel
noncomputable def c1462 : VerifiedNonhalting4 := ⟨c1462M,
  GhostNGram.check_neverHalts c1462M c1462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1462t_closed)⟩
noncomputable def c1463M : Machine 4 := unpackMachine4 392781577
noncomputable def c1463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cef00cc3230380ce03c70f100c0c3cc0c403d
noncomputable def c1463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1463t⟩
theorem c1463t_closed : every (GhostNGram.checkLocal c1463M c1463S 1) c1463t.values = true := by
  decide +kernel
noncomputable def c1463 : VerifiedNonhalting4 := ⟨c1463M,
  GhostNGram.check_neverHalts c1463M c1463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1463t_closed)⟩
noncomputable def c1464M : Machine 4 := unpackMachine4 4232645597
noncomputable def c1464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf0038c0ef00c0f1c3c403100c0c3cc0c4c32
noncomputable def c1464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1464t⟩
theorem c1464t_closed : every (GhostNGram.checkLocal c1464M c1464S 1) c1464t.values = true := by
  decide +kernel
noncomputable def c1464 : VerifiedNonhalting4 := ⟨c1464M,
  GhostNGram.check_neverHalts c1464M c1464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1464t_closed)⟩
noncomputable def c1465M : Machine 4 := unpackMachine4 5512645597
noncomputable def c1465tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb0f133c7cf1f0f303100c303030f00f1
noncomputable def c1465tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333c00ff038003f00f00f
noncomputable def c1465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1465tl c1465tr
noncomputable def c1465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1465t⟩
theorem c1465tl_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tl.values = true := by
  decide +kernel
theorem c1465tr_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465tr.values = true := by
  decide +kernel
theorem c1465t_closed : every (GhostNGram.checkLocal c1465M c1465S 1) c1465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1465tl c1465tr (by decide +kernel) c1465tl_closed c1465tr_closed
noncomputable def c1465 : VerifiedNonhalting4 := ⟨c1465M,
  GhostNGram.check_neverHalts c1465M c1465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1465t_closed)⟩
noncomputable def c1466M : Machine 4 := unpackMachine4 10632645597
noncomputable def c1466tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3332cc0c80332033c400f1303c4ccf1cccf0033c0ccf0303c000c00330cc0f0c031
noncomputable def c1466tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333ccccf0033c3cc33f30cc0cf3c30cf0030c30c330e0c03b300eccc380cc3
noncomputable def c1466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c1466tl c1466tr
noncomputable def c1466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1466t⟩
theorem c1466tl_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466tl.values = true := by
  decide +kernel
theorem c1466tr_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466tr.values = true := by
  decide +kernel
theorem c1466t_closed : every (GhostNGram.checkLocal c1466M c1466S 2) c1466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c1466tl c1466tr (by decide +kernel) c1466tl_closed c1466tr_closed
noncomputable def c1466 : VerifiedNonhalting4 := ⟨c1466M,
  GhostNGram.check_neverHalts c1466M c1466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1466t_closed)⟩
noncomputable def c1467M : Machine 4 := unpackMachine4 11912645597
noncomputable def c1467tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3333c30cf0333ccf0f0cc3c0f0f0033ccc0f0c03c0c0f00330000c00c30000f00c3c
noncomputable def c1467tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c0ecc0383c0ecf3cb3332cc3c8300ecc0c80cf1333c400f1330c4c331303c73c32
noncomputable def c1467tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c1467tll c1467tlr
noncomputable def c1467trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc3cc30cf0c30030f33033cc0c30c300c0cf0033f00c3003ccc380003cc00c3303
noncomputable def c1467trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcccf3033c0ccf3cc3f3c0f3f03c00cf3c03c300fcc03c000fcf30cfcc33003c3c0f
noncomputable def c1467tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15555) c1467trl c1467trr
noncomputable def c1467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c1467tl c1467tr
noncomputable def c1467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c1467t⟩
theorem c1467tll_closed : every (GhostNGram.checkLocal c1467M c1467S 2) c1467tll.values = true := by
  decide +kernel
theorem c1467tlr_closed : every (GhostNGram.checkLocal c1467M c1467S 2) c1467tlr.values = true := by
  decide +kernel
theorem c1467tl_closed : every (GhostNGram.checkLocal c1467M c1467S 2) c1467tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c1467tll c1467tlr (by decide +kernel) c1467tll_closed c1467tlr_closed
theorem c1467trl_closed : every (GhostNGram.checkLocal c1467M c1467S 2) c1467trl.values = true := by
  decide +kernel
theorem c1467trr_closed : every (GhostNGram.checkLocal c1467M c1467S 2) c1467trr.values = true := by
  decide +kernel
theorem c1467tr_closed : every (GhostNGram.checkLocal c1467M c1467S 2) c1467tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15555) c1467trl c1467trr (by decide +kernel) c1467trl_closed c1467trr_closed
theorem c1467t_closed : every (GhostNGram.checkLocal c1467M c1467S 2) c1467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c1467tl c1467tr (by decide +kernel) c1467tl_closed c1467tr_closed
noncomputable def c1467 : VerifiedNonhalting4 := ⟨c1467M,
  GhostNGram.check_neverHalts c1467M c1467S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1467t_closed)⟩
noncomputable def c1468M : Machine 4 := unpackMachine4 14472645597
noncomputable def c1468t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc0ef00c0ff03c70f100c0c3cc0c4c32
noncomputable def c1468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1468t⟩
theorem c1468t_closed : every (GhostNGram.checkLocal c1468M c1468S 1) c1468t.values = true := by
  decide +kernel
noncomputable def c1468 : VerifiedNonhalting4 := ⟨c1468M,
  GhostNGram.check_neverHalts c1468M c1468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1468t_closed)⟩
noncomputable def c1469M : Machine 4 := unpackMachine4 17032645597
noncomputable def c1469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc0ef00c0ff03c70f100c0c3cc0c4c32
noncomputable def c1469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1469t⟩
theorem c1469t_closed : every (GhostNGram.checkLocal c1469M c1469S 1) c1469t.values = true := by
  decide +kernel
noncomputable def c1469 : VerifiedNonhalting4 := ⟨c1469M,
  GhostNGram.check_neverHalts c1469M c1469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1469t_closed)⟩
noncomputable def c1470M : Machine 4 := unpackMachine4 18312645597
noncomputable def c1470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcc0ef00cc3f03c70f100c0c3cc0c4c32
noncomputable def c1470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1470t⟩
theorem c1470t_closed : every (GhostNGram.checkLocal c1470M c1470S 1) c1470t.values = true := by
  decide +kernel
noncomputable def c1470 : VerifiedNonhalting4 := ⟨c1470M,
  GhostNGram.check_neverHalts c1470M c1470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1470t_closed)⟩
noncomputable def c1471M : Machine 4 := unpackMachine4 456693237
noncomputable def c1471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc0d30c8c0ec0c40f100c000cc0330f1
noncomputable def c1471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1471t⟩
theorem c1471t_closed : every (GhostNGram.checkLocal c1471M c1471S 1) c1471t.values = true := by
  decide +kernel
noncomputable def c1471 : VerifiedNonhalting4 := ⟨c1471M,
  GhostNGram.check_neverHalts c1471M c1471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1471t_closed)⟩
noncomputable def c1472M : Machine 4 := unpackMachine4 456693257
noncomputable def c1472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef00f0f13034c3200c703100c000cc0300f1
noncomputable def c1472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1472t⟩
theorem c1472t_closed : every (GhostNGram.checkLocal c1472M c1472S 1) c1472t.values = true := by
  decide +kernel
noncomputable def c1472 : VerifiedNonhalting4 := ⟨c1472M,
  GhostNGram.check_neverHalts c1472M c1472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1472t_closed)⟩
noncomputable def c1473M : Machine 4 := unpackMachine4 456693277
noncomputable def c1473tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f1303c7c0f1003c4c031f00c700f130030000cc0030c030000c30030f00c3c00c
noncomputable def c1473tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf003fc0383003cc03b30320c038f00e000c8300dcc034000d3c3c7f0f1c00370032
noncomputable def c1473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c1473tl c1473tr
noncomputable def c1473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1473t⟩
theorem c1473tl_closed : every (GhostNGram.checkLocal c1473M c1473S 2) c1473tl.values = true := by
  decide +kernel
theorem c1473tr_closed : every (GhostNGram.checkLocal c1473M c1473S 2) c1473tr.values = true := by
  decide +kernel
theorem c1473t_closed : every (GhostNGram.checkLocal c1473M c1473S 2) c1473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c1473tl c1473tr (by decide +kernel) c1473tl_closed c1473tr_closed
noncomputable def c1473 : VerifiedNonhalting4 := ⟨c1473M,
  GhostNGram.check_neverHalts c1473M c1473S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1473t_closed)⟩
noncomputable def c1474M : Machine 4 := unpackMachine4 456693297
noncomputable def c1474t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc033034c32303b03103c700c00c000c00c70f1
noncomputable def c1474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1474t⟩
theorem c1474t_closed : every (GhostNGram.checkLocal c1474M c1474S 1) c1474t.values = true := by
  decide +kernel
noncomputable def c1474 : VerifiedNonhalting4 := ⟨c1474M,
  GhostNGram.check_neverHalts c1474M c1474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1474t_closed)⟩
noncomputable def c1475M : Machine 4 := unpackMachine4 456693337
noncomputable def c1475tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c40cf130030c031003c43330cccc33030000c0303000cc0000c
noncomputable def c1475tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc38f0030c03b300e0cc380ccd3333400cd0c037300d303373032
noncomputable def c1475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c1475tl c1475tr
noncomputable def c1475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1475t⟩
theorem c1475tl_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tl.values = true := by
  decide +kernel
theorem c1475tr_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475tr.values = true := by
  decide +kernel
theorem c1475t_closed : every (GhostNGram.checkLocal c1475M c1475S 2) c1475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c1475tl c1475tr (by decide +kernel) c1475tl_closed c1475tr_closed
noncomputable def c1475 : VerifiedNonhalting4 := ⟨c1475M,
  GhostNGram.check_neverHalts c1475M c1475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1475t_closed)⟩
noncomputable def c1476M : Machine 4 := unpackMachine4 456693357
noncomputable def c1476tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ccccc0000c300300330000c03030cc0c03330
noncomputable def c1476tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c4c0f1033c73031000c4c0310c0c400f1
noncomputable def c1476tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c1476tll c1476tlr
noncomputable def c1476trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33334c0cd03334f00d30034300dcc03400cd
noncomputable def c1476trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc00f330e3c00f300ecc0c8f0320c038330e
noncomputable def c1476tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c1476trl c1476trr
noncomputable def c1476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13) c1476tl c1476tr
noncomputable def c1476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0xfcc3300), c1476t⟩
theorem c1476tll_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476tll.values = true := by
  decide +kernel
theorem c1476tlr_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476tlr.values = true := by
  decide +kernel
theorem c1476tl_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c1476tll c1476tlr (by decide +kernel) c1476tll_closed c1476tlr_closed
theorem c1476trl_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476trl.values = true := by
  decide +kernel
theorem c1476trr_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476trr.values = true := by
  decide +kernel
theorem c1476tr_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c1476trl c1476trr (by decide +kernel) c1476trl_closed c1476trr_closed
theorem c1476t_closed : every (GhostNGram.checkLocal c1476M c1476S 2) c1476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13) c1476tl c1476tr (by decide +kernel) c1476tl_closed c1476tr_closed
noncomputable def c1476 : VerifiedNonhalting4 := ⟨c1476M,
  GhostNGram.check_neverHalts c1476M c1476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1476t_closed)⟩
noncomputable def c1477M : Machine 4 := unpackMachine4 456693377
noncomputable def c1477t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00cf003cc0c800320c0c8300e0c03400f100034c00c000c0000c300c7300d
noncomputable def c1477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xcc3300), c1477t⟩
theorem c1477t_closed : every (GhostNGram.checkLocal c1477M c1477S 2) c1477t.values = true := by
  decide +kernel
noncomputable def c1477 : VerifiedNonhalting4 := ⟨c1477M,
  GhostNGram.check_neverHalts c1477M c1477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1477t_closed)⟩
noncomputable def c1478M : Machine 4 := unpackMachine4 456693397
noncomputable def c1478tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30034ccf100034c0f1300c400f1033c4c00ccccc0000c00cc000300c0c330300ccc00031
noncomputable def c1478tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0030c00f3003ccc3b300e0cc380003cc0c8cccd0c0c8c0cdcc03400cd03334300e
noncomputable def c1478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c1478tl c1478tr
noncomputable def c1478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1478t⟩
theorem c1478tl_closed : every (GhostNGram.checkLocal c1478M c1478S 2) c1478tl.values = true := by
  decide +kernel
theorem c1478tr_closed : every (GhostNGram.checkLocal c1478M c1478S 2) c1478tr.values = true := by
  decide +kernel
theorem c1478t_closed : every (GhostNGram.checkLocal c1478M c1478S 2) c1478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c1478tl c1478tr (by decide +kernel) c1478tl_closed c1478tr_closed
noncomputable def c1478 : VerifiedNonhalting4 := ⟨c1478M,
  GhostNGram.check_neverHalts c1478M c1478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1478t_closed)⟩
noncomputable def c1479M : Machine 4 := unpackMachine4 456693437
noncomputable def c1479tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c40cf1300f0c031003c43330cccc33030000c0303000cc0003c
noncomputable def c1479tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccc38f0030c03b300e0cc380ccd3333400cd0c037300d303373032
noncomputable def c1479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c1479tl c1479tr
noncomputable def c1479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1479t⟩
theorem c1479tl_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tl.values = true := by
  decide +kernel
theorem c1479tr_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479tr.values = true := by
  decide +kernel
theorem c1479t_closed : every (GhostNGram.checkLocal c1479M c1479S 2) c1479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c1479tl c1479tr (by decide +kernel) c1479tl_closed c1479tr_closed
noncomputable def c1479 : VerifiedNonhalting4 := ⟨c1479M,
  GhostNGram.check_neverHalts c1479M c1479S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1479t_closed)⟩
noncomputable def c1480M : Machine 4 := unpackMachine4 456693457
noncomputable def c1480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00fc32303bc0dc3c4c0d30cbc31c0c4c3130f003000f303cf0f00f1
noncomputable def c1480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1480t⟩
theorem c1480t_closed : every (GhostNGram.checkLocal c1480M c1480S 1) c1480t.values = true := by
  decide +kernel
noncomputable def c1480 : VerifiedNonhalting4 := ⟨c1480M,
  GhostNGram.check_neverHalts c1480M c1480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1480t_closed)⟩
noncomputable def c1481M : Machine 4 := unpackMachine4 456693477
noncomputable def c1481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc0d30c8c0ec0c40f100c003cc0f30f1
noncomputable def c1481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1481t⟩
theorem c1481t_closed : every (GhostNGram.checkLocal c1481M c1481S 1) c1481t.values = true := by
  decide +kernel
noncomputable def c1481 : VerifiedNonhalting4 := ⟨c1481M,
  GhostNGram.check_neverHalts c1481M c1481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1481t_closed)⟩
noncomputable def c1482M : Machine 4 := unpackMachine4 456693497
noncomputable def c1482tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c4000d303c4c031003c40cf1000f03330cccc33030000c0303000cc0c03c
noncomputable def c1482tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc00cf003ccc3b300e0cc383003cc0c80ccd3333400cd0c037300d30334300e
noncomputable def c1482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c1482tl c1482tr
noncomputable def c1482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1482t⟩
theorem c1482tl_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tl.values = true := by
  decide +kernel
theorem c1482tr_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482tr.values = true := by
  decide +kernel
theorem c1482t_closed : every (GhostNGram.checkLocal c1482M c1482S 2) c1482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c1482tl c1482tr (by decide +kernel) c1482tl_closed c1482tr_closed
noncomputable def c1482 : VerifiedNonhalting4 := ⟨c1482M,
  GhostNGram.check_neverHalts c1482M c1482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1482t_closed)⟩
noncomputable def c1483M : Machine 4 := unpackMachine4 456693537
noncomputable def c1483tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9aa7ab332a26a9a2ccca82aa7ab332a00550116794000000006000003f3018000010cc0600aa9a2ccca8
noncomputable def c1483tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2aa6fcc32a26a9b330ca8000afcc32a0002b330ca8000bab3f2a0aa9eacfca89aa7ab3f2a0aa9b330ca8
noncomputable def c1483tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 707591336) c1483tlll c1483tllr
noncomputable def c1483tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1980ca0405500002810000000ca0405503567cc000b0cc32a0aa9c330ca89aa70cc32a153503567cc
noncomputable def c1483tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x54d56666705535035663d0155666670553503569b100019866054aa28008b1d54d4045a6c5535011663d
noncomputable def c1483tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94345237) c1483tlrl c1483tlrr
noncomputable def c1483tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2656906185896) c1483tll c1483tlr
noncomputable def c1483trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x155986613405559f984d54d567e6134055599984d54d567e670405566199c154d59866705535599984d
noncomputable def c1483trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9aa60022b68002bf3050e000b0cc1438002800050e2aa6006ad566a9801ab552a8a0000e08002b33050e
noncomputable def c1483trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1457443149901) c1483trll c1483trlr
noncomputable def c1483trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9aa7ab3d59a6a9a2cf5662aa7ab3d59a6a9eacc5662aa68b3159a6a9a2cc5662aa7ab31598aa9a2cf566
noncomputable def c1483trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x54ea00035ad453800040354ea000348caa9c3305669aa6ccc1598aa9bf305669aa6fcc159a6a9c330566
noncomputable def c1483trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732748252518) c1483trrl c1483trrr
noncomputable def c1483tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2656840035034) c1483trl c1483trr
noncomputable def c1483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22911359425) c1483tl c1483tr
noncomputable def c1483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x6b30cd9f9b3320d5808b43307e60ccc3567a2cfd5988b300040000), (unpackWindows 7 3 5 0x1354caa9aa6a015455140028000), c1483t⟩
theorem c1483tlll_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tlll.values = true := by
  decide +kernel
theorem c1483tllr_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tllr.values = true := by
  decide +kernel
theorem c1483tll_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 707591336) c1483tlll c1483tllr (by decide +kernel) c1483tlll_closed c1483tllr_closed
theorem c1483tlrl_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tlrl.values = true := by
  decide +kernel
theorem c1483tlrr_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tlrr.values = true := by
  decide +kernel
theorem c1483tlr_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94345237) c1483tlrl c1483tlrr (by decide +kernel) c1483tlrl_closed c1483tlrr_closed
theorem c1483tl_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2656906185896) c1483tll c1483tlr (by decide +kernel) c1483tll_closed c1483tlr_closed
theorem c1483trll_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483trll.values = true := by
  decide +kernel
theorem c1483trlr_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483trlr.values = true := by
  decide +kernel
theorem c1483trl_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1457443149901) c1483trll c1483trlr (by decide +kernel) c1483trll_closed c1483trlr_closed
theorem c1483trrl_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483trrl.values = true := by
  decide +kernel
theorem c1483trrr_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483trrr.values = true := by
  decide +kernel
theorem c1483trr_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732748252518) c1483trrl c1483trrr (by decide +kernel) c1483trrl_closed c1483trrr_closed
theorem c1483tr_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2656840035034) c1483trl c1483trr (by decide +kernel) c1483trl_closed c1483trr_closed
theorem c1483t_closed : every (GhostNGram.checkLocal c1483M c1483S 2) c1483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22911359425) c1483tl c1483tr (by decide +kernel) c1483tl_closed c1483tr_closed
noncomputable def c1483 : VerifiedNonhalting4 := ⟨c1483M,
  GhostNGram.check_neverHalts c1483M c1483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1483t_closed)⟩
noncomputable def c1484M : Machine 4 := unpackMachine4 456693557
noncomputable def c1484tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f1f00c400f10c3c7c03c000c0003c300f0c031
noncomputable def c1484tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c00cf00efc03b3032fc3c4300dcc034300e
noncomputable def c1484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c1484tl c1484tr
noncomputable def c1484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 7 3 2 0x3f3f30fc300), c1484t⟩
theorem c1484tl_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484tl.values = true := by
  decide +kernel
theorem c1484tr_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484tr.values = true := by
  decide +kernel
theorem c1484t_closed : every (GhostNGram.checkLocal c1484M c1484S 2) c1484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c1484tl c1484tr (by decide +kernel) c1484tl_closed c1484tr_closed
noncomputable def c1484 : VerifiedNonhalting4 := ⟨c1484M,
  GhostNGram.check_neverHalts c1484M c1484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1484t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
