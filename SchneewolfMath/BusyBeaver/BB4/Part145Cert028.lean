import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c2474M : Machine 4 := unpackMachine4 8513996477
noncomputable def c2474tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x86e167e02abb30007056c063b300070dd800005b3e167a80000586e1653c063b3659f0dd82abb3001967a82abb3659967a8000050000050c00000000001802a8e5000001800000085996c240000500e167a8
noncomputable def c2474tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xecd556599663d0013500e1663d0031d00e169b10031db3e169b1ecd550019663d0154700003815000001c2cf81500000dc2cf28101547000002810000000003281ecd550000060d000007c2cf815
noncomputable def c2474tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 751736945837420) c2474tll c2474tlr
noncomputable def c2474trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x97c2cfac2000181c2cceda5766ab32cfac25766a00003ac25766a032cfac2000091c2cfac20031d00e1b84d0031db3e1b84d0155d032cf84d0155d00e1b9c10155db3e1b9c10155db32cf84d000aa00000382
noncomputable def c2474trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x181c370b77000187c370b77000091c2ccb57000097c2ccb57000aa659f0b775766a0000cb575766a032ccb5700000859f0483000aa1c370eda000aa7c370eda000aa00070b1f5766ab32ccb57
noncomputable def c2474tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 105162526426) c2474trl c2474trr
noncomputable def c2474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1330162787901) c2474tl c2474tr
noncomputable def c2474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 22 4 5 0xb3e1b00e1b86e16b3e1600e1665996001967c3701c370659f0000707c2cf1c2cfb32cf032cf7c2cc1c2ccb32cc032cc0000c0000300000), (unpackWindows 10 4 5 0x31d0155d000182abb35766a000aa00009015470000500000), c2474t⟩
theorem c2474tll_closed : every (GhostNGram.checkLocal c2474M c2474S 3) c2474tll.values = true := by
  decide +kernel
theorem c2474tlr_closed : every (GhostNGram.checkLocal c2474M c2474S 3) c2474tlr.values = true := by
  decide +kernel
theorem c2474tl_closed : every (GhostNGram.checkLocal c2474M c2474S 3) c2474tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 751736945837420) c2474tll c2474tlr (by decide +kernel) c2474tll_closed c2474tlr_closed
theorem c2474trl_closed : every (GhostNGram.checkLocal c2474M c2474S 3) c2474trl.values = true := by
  decide +kernel
theorem c2474trr_closed : every (GhostNGram.checkLocal c2474M c2474S 3) c2474trr.values = true := by
  decide +kernel
theorem c2474tr_closed : every (GhostNGram.checkLocal c2474M c2474S 3) c2474tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 105162526426) c2474trl c2474trr (by decide +kernel) c2474trl_closed c2474trr_closed
theorem c2474t_closed : every (GhostNGram.checkLocal c2474M c2474S 3) c2474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1330162787901) c2474tl c2474tr (by decide +kernel) c2474tl_closed c2474tr_closed
noncomputable def c2474 : VerifiedNonhalting4 := ⟨c2474M,
  GhostNGram.check_neverHalts c2474M c2474S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2474t_closed)⟩
noncomputable def c2475M : Machine 4 := unpackMachine4 8577996477
noncomputable def c2475tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4e3e01c3b6400042cf81500010b3f494000000328100133859f80aa380002812a8e000e0571fece739c0c7fa01ce7031fe8e739c0000a3859ea0000000018051ca0000600002800050cc7fa000e700004c2ccc54
noncomputable def c2475tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x27139c2dfc004c2cfaeb027039c2dfc09ace1663f015401c2c7c09a8e1663f00130b3eb0c00059f04830270385bec809c4e16fb24e3f39ce1d538fce70ed94e3e01ce1d538f8e7387501540000e0800059fa483
noncomputable def c2475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1344205688537) c2475tl c2475tr
noncomputable def c2475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1385870b4e731ce601ce7380e7000e10b3c0018000), (unpackWindows 7 3 5 0x9c7c09c00aa0012551c0028000), c2475t⟩
theorem c2475tl_closed : every (GhostNGram.checkLocal c2475M c2475S 2) c2475tl.values = true := by
  decide +kernel
theorem c2475tr_closed : every (GhostNGram.checkLocal c2475M c2475S 2) c2475tr.values = true := by
  decide +kernel
theorem c2475t_closed : every (GhostNGram.checkLocal c2475M c2475S 2) c2475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1344205688537) c2475tl c2475tr (by decide +kernel) c2475tl_closed c2475tr_closed
noncomputable def c2475 : VerifiedNonhalting4 := ⟨c2475M,
  GhostNGram.check_neverHalts c2475M c2475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2475t_closed)⟩
noncomputable def c2476M : Machine 4 := unpackMachine4 8769996477
noncomputable def c2476tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a8e000e054aa380002810000000ca040003e09281000b47c2c900028e147a8000000006014728000180000a0001430002d1947d8
noncomputable def c2476tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16d0a3293c00051f0483015401c287c05b328ca4f01540000e0805b328f9c200010a3e054b69d19463d2da638518f405b428f9c2
noncomputable def c2476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53016597) c2476tl c2476tr
noncomputable def c2476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x70a5194a3e001c2147b28f8518ca300018000), (unpackWindows 5 3 5 0xb60154551c0028000), c2476t⟩
theorem c2476tl_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476tl.values = true := by
  decide +kernel
theorem c2476tr_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476tr.values = true := by
  decide +kernel
theorem c2476t_closed : every (GhostNGram.checkLocal c2476M c2476S 2) c2476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53016597) c2476tl c2476tr (by decide +kernel) c2476tl_closed c2476tr_closed
noncomputable def c2476 : VerifiedNonhalting4 := ⟨c2476M,
  GhostNGram.check_neverHalts c2476M c2476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2476t_closed)⟩
noncomputable def c2477M : Machine 4 := unpackMachine4 8833996477
noncomputable def c2477tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x328100016a0ca04002c5d46a85666ea362e0aa38000281000a0001430002bad450c0000000060147280001800000eb506000028dd46a8
noncomputable def c2477tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x35d6a1f0154d8ba99c05535d6cd2000146b920c055006ea1f2ab346ba76405500003820000ea35c54003d1aeb252ab346c5d3400035c9382
noncomputable def c2477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731083978517) c2477tl c2477tr
noncomputable def c2477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd759d6a45d41ba946c5b1751ae00dcea340018000), (unpackWindows 5 3 5 0x15590154551c0028000), c2477t⟩
theorem c2477tl_closed : every (GhostNGram.checkLocal c2477M c2477S 2) c2477tl.values = true := by
  decide +kernel
theorem c2477tr_closed : every (GhostNGram.checkLocal c2477M c2477S 2) c2477tr.values = true := by
  decide +kernel
theorem c2477t_closed : every (GhostNGram.checkLocal c2477M c2477S 2) c2477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731083978517) c2477tl c2477tr (by decide +kernel) c2477tl_closed c2477tr_closed
noncomputable def c2477 : VerifiedNonhalting4 := ⟨c2477M,
  GhostNGram.check_neverHalts c2477M c2477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2477t_closed)⟩
noncomputable def c2478M : Machine 4 := unpackMachine4 8897996477
noncomputable def c2478t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x106b920c055006e81f0000e4a520c0550000382000094a520c00035c94832a8e000dc54aa380002810000000ca04002800050c000000006014728000180000a3741aa00003a0d715
noncomputable def c2478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xdd0835c01b9d06b5c9725294a40018000), (unpackWindows 4 3 5 0x154551c0028000), c2478t⟩
theorem c2478t_closed : every (GhostNGram.checkLocal c2478M c2478S 2) c2478t.values = true := by
  decide +kernel
noncomputable def c2478 : VerifiedNonhalting4 := ⟨c2478M,
  GhostNGram.check_neverHalts c2478M c2478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2478t_closed)⟩
noncomputable def c2479M : Machine 4 := unpackMachine4 9089996477
noncomputable def c2479tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x8a8070574455fd833b800578070ee0455f0633b81157818cee0455ec633b811578e0cee000370ec3b2000db3b0ec8000b0ec3b20002800050c000000006014728000180000acec3b21157800cee0
noncomputable def c2479tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x22a06760f408ab19d83d022b0661ea408a81987a9022ac661ea40028e187a90001d876056aab800060d2a8e000e0540000003281022b0ec15d0aa380002810001d848a040007612da1
noncomputable def c2479tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 37232510324) c2479tll c2479tlr
noncomputable def c2479trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x11550003bc2aaaf0ec19d40550000382aaae01c19d6aab8e0c675aaafd8319d6aabb3b0675aaaec6319d6aab800c675aaae06319d4004761dac1000a38760f40040e1dac10001d8761b6aabc18c675
noncomputable def c2479trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4554383317d155760cc5f4554c63317d155000cc5f4554063317d155418cc5f015401c307c00043b040300010ec245d1550e1dbc24554c676f09155419dbc24555d876f0800433b0957
noncomputable def c2479tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1191049812930) c2479trl c2479trr
noncomputable def c2479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 37247113277) c2479tl c2479tr
noncomputable def c2479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xec3a38760ceb19d033b0ec19d80070ec1838320c6318c031800300018000), (unpackWindows 7 3 5 0x45515500aa0010551c0028000), c2479t⟩
theorem c2479tll_closed : every (GhostNGram.checkLocal c2479M c2479S 2) c2479tll.values = true := by
  decide +kernel
theorem c2479tlr_closed : every (GhostNGram.checkLocal c2479M c2479S 2) c2479tlr.values = true := by
  decide +kernel
theorem c2479tl_closed : every (GhostNGram.checkLocal c2479M c2479S 2) c2479tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 37232510324) c2479tll c2479tlr (by decide +kernel) c2479tll_closed c2479tlr_closed
theorem c2479trl_closed : every (GhostNGram.checkLocal c2479M c2479S 2) c2479trl.values = true := by
  decide +kernel
theorem c2479trr_closed : every (GhostNGram.checkLocal c2479M c2479S 2) c2479trr.values = true := by
  decide +kernel
theorem c2479tr_closed : every (GhostNGram.checkLocal c2479M c2479S 2) c2479tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1191049812930) c2479trl c2479trr (by decide +kernel) c2479trl_closed c2479trr_closed
theorem c2479t_closed : every (GhostNGram.checkLocal c2479M c2479S 2) c2479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 37247113277) c2479tl c2479tr (by decide +kernel) c2479tl_closed c2479tr_closed
noncomputable def c2479 : VerifiedNonhalting4 := ⟨c2479M,
  GhostNGram.check_neverHalts c2479M c2479S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2479t_closed)⟩
noncomputable def c2480M : Machine 4 := unpackMachine4 9153996477
noncomputable def c2480tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x578070dd80033063376000c8e0cdd80033b833760002c370dc8000000006014728000180000a000143000cb18cdd8
noncomputable def c2480tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x319b8650001065b2840028e167a9000a386e0f40006e1b8150000000ca040006e122812a8e000e0540003196ca1
noncomputable def c2480tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731083965057) c2480tll c2480tlr
noncomputable def c2480trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4419bac2022b0dc19b405500003820010c66eb0808aee0c66d022ac6319b408ac18c66d022a38319b408a807066d
noncomputable def c2480trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x46e0cb570010c632d5c004418cb5700103832d5c00043709170011b86eb08000337040300010dc100c0550070b1f
noncomputable def c2480tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1088535234) c2480trl c2480trr
noncomputable def c2480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68794469) c2480tl c2480tr
noncomputable def c2480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xdc36386e0cdb19b86e001c37060e0c8318c6300018000), (unpackWindows 5 3 5 0xaa0010551c0028000), c2480t⟩
theorem c2480tll_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480tll.values = true := by
  decide +kernel
theorem c2480tlr_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480tlr.values = true := by
  decide +kernel
theorem c2480tl_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731083965057) c2480tll c2480tlr (by decide +kernel) c2480tll_closed c2480tlr_closed
theorem c2480trl_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480trl.values = true := by
  decide +kernel
theorem c2480trr_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480trr.values = true := by
  decide +kernel
theorem c2480tr_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1088535234) c2480trl c2480trr (by decide +kernel) c2480trl_closed c2480trr_closed
theorem c2480t_closed : every (GhostNGram.checkLocal c2480M c2480S 2) c2480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68794469) c2480tl c2480tr (by decide +kernel) c2480tl_closed c2480tr_closed
noncomputable def c2480 : VerifiedNonhalting4 := ⟨c2480M,
  GhostNGram.check_neverHalts c2480M c2480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2480t_closed)⟩
noncomputable def c2481M : Machine 4 := unpackMachine4 9345996477
noncomputable def c2481tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0xa8593c0000323782a164f00030c8de000001435235235801285930c8d48d6004a1654323523580000058d48d48d6000001548d420a0c000000516710485000000148d4203000000000000000c00528714000000300000005000000283004a164032352358
noncomputable def c2481tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x14a8590000d42a3052a164032350a8c00014f0000d48de000003c35235237800000f8d48d48de0a8593c00d4323782a164f32350c8de0a8593c350c323782a164f30c30c8de0a8593d430c323782a164f8d430c8de0a8593d48d432378
noncomputable def c2481tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 758174565942895480) c2481tlll c2481tllr
noncomputable def c2481tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x52a164030c78f2914a85930c31e3ca400000148d48d41585929b0000003034014a1c00000d41514a85900031e3ca400000000000c5010000008d4203140452a166352350a8c14a85950c8d42a3052a164352350a8c005287000000140400000148d458501
noncomputable def c2481tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x52352350f400000148d478f4914a8590d432350f452a166350c8d43d00000500352350f452a164030c8d43d14a85930c32350f400001400d478f2914a8590d431e3ca452a166350c78f2914a85900032350f452a165430c8d43d
noncomputable def c2481tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 372134470062935849) c2481tlrl c2481tlrr
noncomputable def c2481tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 372134435727149708) c2481tll c2481tlr
noncomputable def c2481trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x2164a6e350c30c8d85929b00350c3236164a6d430c30c8d85929b00c30c3236164a6cc30c30c8d85929b0d430c3234000528c8d459c8585929b00000c3234001284c8d48d4650052a13235236544014a8548d48d9510004a132351665c6164a6c000c30c8d
noncomputable def c2481trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x128d459c8508a8592800000db5200014a0000001c0800052835235212200014a8d48d4848a164a6d432350c8d85929b0d48d43236164a6c032350c8d85929b52350c3236164a6c000350c8d85929b30c8d43236164a6e352350c8d
noncomputable def c2481trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2406231498396208269) c2481trll c2481trlr
noncomputable def c2481trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 13 0x1635167102b0052a100c8d4599c0000003523516172a164a5235236d4800000235235080300014a0000d4787ca8592a350c8db522a164a0035236d48a85929430c8db522a164a00c3236d48a85928c30c8db522a164a0d43236d48a85928c8d48db52
noncomputable def c2481trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x2a164a52350c79bc00004a352351e872a164a8d430c79bca8592800d431e6f2a164a32350c79bca85928c30c31e6f2a164a50c30c79bca85928000c31e6f0052a150c8d4599ca85928000031e6f2a164a00c30c79bca85928350c31e6f
noncomputable def c2481trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 5814544747533927) c2481trrl c2481trrr
noncomputable def c2481tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 758173190748429138) c2481trl c2481trr
noncomputable def c2481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 5814492588464465) c2481tl c2481tr
noncomputable def c2481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 30 4 6 0x5235233235230035238d43230d432350c32330c32300c3230003238d459c3235168d48d40d48d450c8d430c8d400c8d40000d452350c32350c00350c8d430c0d430c50c30c30c30c00c30c00030c00000c523508000003000000), (unpackWindows 9 4 6 0x4a10052a114a8590000122a164a00014a005287000005000000), c2481t⟩
theorem c2481tlll_closed : every (GhostNGram.checkLocal c2481M c2481S 3) c2481tlll.values = true := by
  decide +kernel
theorem c2481tllr_closed : every (GhostNGram.checkLocal c2481M c2481S 3) c2481tllr.values = true := by
  decide +kernel
theorem c2481tll_closed : every (GhostNGram.checkLocal c2481M c2481S 3) c2481tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 758174565942895480) c2481tlll c2481tllr (by decide +kernel) c2481tlll_closed c2481tllr_closed
theorem c2481tlrl_closed : every (GhostNGram.checkLocal c2481M c2481S 3) c2481tlrl.values = true := by
  decide +kernel
theorem c2481tlrr_closed : every (GhostNGram.checkLocal c2481M c2481S 3) c2481tlrr.values = true := by
  decide +kernel
theorem c2481tlr_closed : every (GhostNGram.checkLocal c2481M c2481S 3) c2481tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 372134470062935849) c2481tlrl c2481tlrr (by decide +kernel) c2481tlrl_closed c2481tlrr_closed
theorem c2481tl_closed : every (GhostNGram.checkLocal c2481M c2481S 3) c2481tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 372134435727149708) c2481tll c2481tlr (by decide +kernel) c2481tll_closed c2481tlr_closed
theorem c2481trll_closed : every (GhostNGram.checkLocal c2481M c2481S 3) c2481trll.values = true := by
  decide +kernel
theorem c2481trlr_closed : every (GhostNGram.checkLocal c2481M c2481S 3) c2481trlr.values = true := by
  decide +kernel
theorem c2481trl_closed : every (GhostNGram.checkLocal c2481M c2481S 3) c2481trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2406231498396208269) c2481trll c2481trlr (by decide +kernel) c2481trll_closed c2481trlr_closed
theorem c2481trrl_closed : every (GhostNGram.checkLocal c2481M c2481S 3) c2481trrl.values = true := by
  decide +kernel
theorem c2481trrr_closed : every (GhostNGram.checkLocal c2481M c2481S 3) c2481trrr.values = true := by
  decide +kernel
theorem c2481trr_closed : every (GhostNGram.checkLocal c2481M c2481S 3) c2481trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 5814544747533927) c2481trrl c2481trrr (by decide +kernel) c2481trrl_closed c2481trrr_closed
theorem c2481tr_closed : every (GhostNGram.checkLocal c2481M c2481S 3) c2481tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 758173190748429138) c2481trl c2481trr (by decide +kernel) c2481trl_closed c2481trr_closed
theorem c2481t_closed : every (GhostNGram.checkLocal c2481M c2481S 3) c2481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 5814492588464465) c2481tl c2481tr (by decide +kernel) c2481tl_closed c2481tr_closed
noncomputable def c2481 : VerifiedNonhalting4 := ⟨c2481M,
  GhostNGram.check_neverHalts c2481M c2481S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2481t_closed)⟩
noncomputable def c2482M : Machine 4 := unpackMachine4 9473996477
noncomputable def c2482tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c0ff303c3c0f330000c0f0300ccc03f30
noncomputable def c2482tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc73c310ccc40c313ffc0300ccc0c43c31
noncomputable def c2482tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c2482tll c2482tlr
noncomputable def c2482tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c3cc30f03c3c0303300c80c3200c3c3fcd0cf3733cd0f33430cdcc3340ccdcf3373fcd
noncomputable def c2482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2482tl c2482tr
noncomputable def c2482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2482t⟩
theorem c2482tll_closed : every (GhostNGram.checkLocal c2482M c2482S 2) c2482tll.values = true := by
  decide +kernel
theorem c2482tlr_closed : every (GhostNGram.checkLocal c2482M c2482S 2) c2482tlr.values = true := by
  decide +kernel
theorem c2482tl_closed : every (GhostNGram.checkLocal c2482M c2482S 2) c2482tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c2482tll c2482tlr (by decide +kernel) c2482tll_closed c2482tlr_closed
theorem c2482tr_closed : every (GhostNGram.checkLocal c2482M c2482S 2) c2482tr.values = true := by
  decide +kernel
theorem c2482t_closed : every (GhostNGram.checkLocal c2482M c2482S 2) c2482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2482tl c2482tr (by decide +kernel) c2482tl_closed c2482tr_closed
noncomputable def c2482 : VerifiedNonhalting4 := ⟨c2482M,
  GhostNGram.check_neverHalts c2482M c2482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2482t_closed)⟩
noncomputable def c2483M : Machine 4 := unpackMachine4 9729996477
noncomputable def c2483tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb0fc3fc00578070fe0000acfc3fc13578e0cfe04d5ec633f81357c18cfe04d5ff833f81357800cfe0000b0fc3f2009ac3f0fc8000acfc3f20000000018051ca0000600002800050c026acfc3f21357818cfe0
noncomputable def c2483tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x26ac67e0f40028e187a9026a067e0f409ab1987a90001f84b49409a81987a9026b0661ea4aa380038150001f870a06aab800060d0000000ca0409ab3f057c026b0fc15f0aa380002810001f848a040007e1f815
noncomputable def c2483tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41473738108) c2483tll c2483tlr
noncomputable def c2483trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4d54000ef0aaabc3f067d01540000e0aaab807067daaae38319f6aabfe0c67daaaecfc19f6aabb18c67daaae00319f6aab818c67d0013f87e1540028e1f83d0012387eb04004fe1fac10013f84aba6aabc18c67d
noncomputable def c2483trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4d55f83317d355418cc5f4d54383317d355018cc5f0012cfc255d355000cc5f4d54c63317c0550070c1f0001096920c00043f09174d55f87ef09355319fbc24d55067ef093550e1fbc200010fc120c00043f0e27
noncomputable def c2483tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328488774594) c2483trl c2483trr
noncomputable def c2483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41542088765) c2483tl c2483tr
noncomputable def c2483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x7e1f1c3f067d8cf819ffc250fc19f80070fc1838320c6318c031800300018000), (unpackWindows 7 3 5 0x4d535500aa0012551c0028000), c2483t⟩
theorem c2483tll_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483tll.values = true := by
  decide +kernel
theorem c2483tlr_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483tlr.values = true := by
  decide +kernel
theorem c2483tl_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41473738108) c2483tll c2483tlr (by decide +kernel) c2483tll_closed c2483tlr_closed
theorem c2483trl_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483trl.values = true := by
  decide +kernel
theorem c2483trr_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483trr.values = true := by
  decide +kernel
theorem c2483tr_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328488774594) c2483trl c2483trr (by decide +kernel) c2483trl_closed c2483trr_closed
theorem c2483t_closed : every (GhostNGram.checkLocal c2483M c2483S 2) c2483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41542088765) c2483tl c2483tr (by decide +kernel) c2483tl_closed c2483tr_closed
noncomputable def c2483 : VerifiedNonhalting4 := ⟨c2483M,
  GhostNGram.check_neverHalts c2483M c2483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2483t_closed)⟩
noncomputable def c2484M : Machine 4 := unpackMachine4 9793996477
noncomputable def c2484tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2c3b0ec8015e01c3b8137ff615ac04dff0ad6b0137fd6b5ac04dfe01c2ac137fc3b0ab0000000006014728000180000a000143137f8e15ac0
noncomputable def c2484tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x26fd833f840028e187a9000a38760f409b8e0cfe10001d8760540004198d250000000ca0400076122812a8e000e0540005618d25
noncomputable def c2484tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731083965057) c2484tll c2484tlr
noncomputable def c2484trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x13d876f0809bd6b587d01540000e080048e1dbc2026e38561f409bf61587d026f5ac3f8409b8070675026f0ec19d409bc2b587d
noncomputable def c2484trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x135ac317c0048e0cc5f0013d83317c004c2b0c5f00010c6920c00043b091700135862fa800043b04830000cc6920c0550070c1f
noncomputable def c2484tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1276742634) c2484trl c2484trr
noncomputable def c2484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41811644385) c2484tl c2484tr
noncomputable def c2484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xec3a3876b0c4198ad6b0ad7b0a8e1587615ac21580070ec1838300018000), (unpackWindows 6 3 5 0x9b80aa0012551c0028000), c2484t⟩
theorem c2484tll_closed : every (GhostNGram.checkLocal c2484M c2484S 2) c2484tll.values = true := by
  decide +kernel
theorem c2484tlr_closed : every (GhostNGram.checkLocal c2484M c2484S 2) c2484tlr.values = true := by
  decide +kernel
theorem c2484tl_closed : every (GhostNGram.checkLocal c2484M c2484S 2) c2484tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731083965057) c2484tll c2484tlr (by decide +kernel) c2484tll_closed c2484tlr_closed
theorem c2484trl_closed : every (GhostNGram.checkLocal c2484M c2484S 2) c2484trl.values = true := by
  decide +kernel
theorem c2484trr_closed : every (GhostNGram.checkLocal c2484M c2484S 2) c2484trr.values = true := by
  decide +kernel
theorem c2484tr_closed : every (GhostNGram.checkLocal c2484M c2484S 2) c2484tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1276742634) c2484trl c2484trr (by decide +kernel) c2484trl_closed c2484trr_closed
theorem c2484t_closed : every (GhostNGram.checkLocal c2484M c2484S 2) c2484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41811644385) c2484tl c2484tr (by decide +kernel) c2484tl_closed c2484tr_closed
noncomputable def c2484 : VerifiedNonhalting4 := ⟨c2484M,
  GhostNGram.check_neverHalts c2484M c2484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2484t_closed)⟩
noncomputable def c2485M : Machine 4 := unpackMachine4 10049996477
noncomputable def c2485tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x578e0cdd8015fb833760002c370dc8015ec633760057c18cdd8000acdc3090002c370c24000000006014728000180000a0001430002b370dc8
noncomputable def c2485tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa386e0f40028e167a9000ac66e0f4002c19b83d0001b848a04aa380038152a8e0000a0400000032810001b824a040006e1b815
noncomputable def c2485tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23488564696) c2485tll c2485tlr
noncomputable def c2485trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x170c66eb08b8ab37066d2e2b0dc19b405500003822e2a38319b4b8aee0c66d000b0659f84b8ab18c66d2e2b06319b4b8a807066d
noncomputable def c2485trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x171b832d5c05c318cb5701710632d5c05c0e0cb570000cdc245c00043709170170386eb0805c6e1bac200010dc120c0550070b1f
noncomputable def c2485tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24764857026) c2485trl c2485trr
noncomputable def c2485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723085281) c2485tl c2485tr
noncomputable def c2485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x6e1b1c37066d8cdc37066e001c37060e0c8318c6300018000), (unpackWindows 5 3 5 0xb80154551c0028000), c2485t⟩
theorem c2485tll_closed : every (GhostNGram.checkLocal c2485M c2485S 2) c2485tll.values = true := by
  decide +kernel
theorem c2485tlr_closed : every (GhostNGram.checkLocal c2485M c2485S 2) c2485tlr.values = true := by
  decide +kernel
theorem c2485tl_closed : every (GhostNGram.checkLocal c2485M c2485S 2) c2485tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23488564696) c2485tll c2485tlr (by decide +kernel) c2485tll_closed c2485tlr_closed
theorem c2485trl_closed : every (GhostNGram.checkLocal c2485M c2485S 2) c2485trl.values = true := by
  decide +kernel
theorem c2485trr_closed : every (GhostNGram.checkLocal c2485M c2485S 2) c2485trr.values = true := by
  decide +kernel
theorem c2485tr_closed : every (GhostNGram.checkLocal c2485M c2485S 2) c2485tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24764857026) c2485trl c2485trr (by decide +kernel) c2485trl_closed c2485trr_closed
theorem c2485t_closed : every (GhostNGram.checkLocal c2485M c2485S 2) c2485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723085281) c2485tl c2485tr (by decide +kernel) c2485tl_closed c2485tr_closed
noncomputable def c2485 : VerifiedNonhalting4 := ⟨c2485M,
  GhostNGram.check_neverHalts c2485M c2485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2485t_closed)⟩
noncomputable def c2486M : Machine 4 := unpackMachine4 10113996477
noncomputable def c2486tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xea48a04aa380037152a8e0000a04000000328100017740a04002d2eebc0015a01baf20002800050c000000006014728000180000aebbaf00002ddd4bc8
noncomputable def c2486tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15401ba47c0005dd491f0000ebb920c00052ee4830000ebba05c0028dd773501540000e08003d2eea250000ea5dc54003baeea25000a3749aa40005dc9382
noncomputable def c2486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98400021) c2486tl c2486tr
noncomputable def c2486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x3a97bbae375eeea52ee75dc01b80018000), (unpackWindows 4 3 5 0x154551c0028000), c2486t⟩
theorem c2486tl_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486tl.values = true := by
  decide +kernel
theorem c2486tr_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486tr.values = true := by
  decide +kernel
theorem c2486t_closed : every (GhostNGram.checkLocal c2486M c2486S 2) c2486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98400021) c2486tl c2486tr (by decide +kernel) c2486tl_closed c2486tr_closed
noncomputable def c2486 : VerifiedNonhalting4 := ⟨c2486M,
  GhostNGram.check_neverHalts c2486M c2486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2486t_closed)⟩
noncomputable def c2487M : Machine 4 := unpackMachine4 10245196477
noncomputable def c2487tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3030c3c30c0cffc000cf033cf0fcc00f00cc0030c0c3c30ccc03f0
noncomputable def c2487tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f1f3c43f1c3c7f3103c4cf1f0c7fcc30c43cc3333ccc3f30f31
noncomputable def c2487tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c2487tll c2487tlr
noncomputable def c2487trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcb0f20fcb332f0c833203cb032ff34032f334c0d3c34ccd3f34c32
noncomputable def c2487trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0fc03f3ce003c30fc33b30e033bc0ec038c0e0c383ce
noncomputable def c2487tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2487trl c2487trr
noncomputable def c2487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2487tl c2487tr
noncomputable def c2487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2487t⟩
theorem c2487tll_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tll.values = true := by
  decide +kernel
theorem c2487tlr_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tlr.values = true := by
  decide +kernel
theorem c2487tl_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c2487tll c2487tlr (by decide +kernel) c2487tll_closed c2487tlr_closed
theorem c2487trl_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487trl.values = true := by
  decide +kernel
theorem c2487trr_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487trr.values = true := by
  decide +kernel
theorem c2487tr_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2487trl c2487trr (by decide +kernel) c2487trl_closed c2487trr_closed
theorem c2487t_closed : every (GhostNGram.checkLocal c2487M c2487S 1) c2487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2487tl c2487tr (by decide +kernel) c2487tl_closed c2487tr_closed
noncomputable def c2487 : VerifiedNonhalting4 := ⟨c2487M,
  GhostNGram.check_neverHalts c2487M c2487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2487t_closed)⟩
noncomputable def c2488M : Machine 4 := unpackMachine4 10251596477
noncomputable def c2488tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff30c313c33f0cf333ff03033f3000c3c30f3c3c0c
noncomputable def c2488tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f37fcd3c34ccdf334cf13fc40f13cc7f31c3c4c0d
noncomputable def c2488tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2488tll c2488tlr
noncomputable def c2488trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038c0e0fcb3f2003b33203cbc32c0c8c320ccb0f2
noncomputable def c2488trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0fc03c30fcc3c3cecf380ce0c3b30ec33800f
noncomputable def c2488tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2488trl c2488trr
noncomputable def c2488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2488tl c2488tr
noncomputable def c2488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2488t⟩
theorem c2488tll_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488tll.values = true := by
  decide +kernel
theorem c2488tlr_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488tlr.values = true := by
  decide +kernel
theorem c2488tl_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2488tll c2488tlr (by decide +kernel) c2488tll_closed c2488tlr_closed
theorem c2488trl_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488trl.values = true := by
  decide +kernel
theorem c2488trr_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488trr.values = true := by
  decide +kernel
theorem c2488tr_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2488trl c2488trr (by decide +kernel) c2488trl_closed c2488trr_closed
theorem c2488t_closed : every (GhostNGram.checkLocal c2488M c2488S 1) c2488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2488tl c2488tr (by decide +kernel) c2488tl_closed c2488tr_closed
noncomputable def c2488 : VerifiedNonhalting4 := ⟨c2488M,
  GhostNGram.check_neverHalts c2488M c2488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2488t_closed)⟩
noncomputable def c2489M : Machine 4 := unpackMachine4 10261196477
noncomputable def c2489tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x456e01c62c0abb80038b02aee01c62c0002800040c0000000060107280001800000c938600002b24e40c
noncomputable def c2489tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15601b2f2400049c32812a0e000d854a838000281456e38c62c0abbc6318b0456f18c62c00000003281
noncomputable def c2489tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737541298352) c2489tll c2489tlr
noncomputable def c2489trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a2b18c5974a8a8e3165d015718c5974055807165d2a2a38b2f24055c62cbc92a2b18b2f240558e3165d
noncomputable def c2489trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15118b255c0028e2c92f000b18b24bc0544592aba00011649c580028d925a2000b1649688054006c91f
noncomputable def c2489tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548579202) c2489trl c2489trr
noncomputable def c2489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22966094793) c2489tl c2489tr
noncomputable def c2489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x22c946311c6201c5927462c1c5801b00018000), (unpackWindows 6 3 5 0xa8a80ab0150541c0028000), c2489t⟩
theorem c2489tll_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489tll.values = true := by
  decide +kernel
theorem c2489tlr_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489tlr.values = true := by
  decide +kernel
theorem c2489tl_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737541298352) c2489tll c2489tlr (by decide +kernel) c2489tll_closed c2489tlr_closed
theorem c2489trl_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489trl.values = true := by
  decide +kernel
theorem c2489trr_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489trr.values = true := by
  decide +kernel
theorem c2489tr_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548579202) c2489trl c2489trr (by decide +kernel) c2489trl_closed c2489trr_closed
theorem c2489t_closed : every (GhostNGram.checkLocal c2489M c2489S 2) c2489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22966094793) c2489tl c2489tr (by decide +kernel) c2489tl_closed c2489tr_closed
noncomputable def c2489 : VerifiedNonhalting4 := ⟨c2489M,
  GhostNGram.check_neverHalts c2489M c2489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2489t_closed)⟩
noncomputable def c2490M : Machine 4 := unpackMachine4 10267596477
noncomputable def c2490tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff30c313c33f0cf333ff03033f3000c3c30f3c3c0c
noncomputable def c2490tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0d3334ff1ffc4c0dc3c4cf13cc7f3103c7cf1
noncomputable def c2490tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2490tll c2490tlr
noncomputable def c2490trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc800e3ccbf32c3c8c32f0c80323f37fcdc0cb332
noncomputable def c2490trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3f00f0c3f30fc33b3ce303bc0ecc3800f
noncomputable def c2490tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c2490trl c2490trr
noncomputable def c2490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2490tl c2490tr
noncomputable def c2490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2490t⟩
theorem c2490tll_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490tll.values = true := by
  decide +kernel
theorem c2490tlr_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490tlr.values = true := by
  decide +kernel
theorem c2490tl_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2490tll c2490tlr (by decide +kernel) c2490tll_closed c2490tlr_closed
theorem c2490trl_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490trl.values = true := by
  decide +kernel
theorem c2490trr_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490trr.values = true := by
  decide +kernel
theorem c2490tr_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c2490trl c2490trr (by decide +kernel) c2490trl_closed c2490trr_closed
theorem c2490t_closed : every (GhostNGram.checkLocal c2490M c2490S 1) c2490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2490tl c2490tr (by decide +kernel) c2490tl_closed c2490tr_closed
noncomputable def c2490 : VerifiedNonhalting4 := ⟨c2490M,
  GhostNGram.check_neverHalts c2490M c2490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2490t_closed)⟩
noncomputable def c2491M : Machine 4 := unpackMachine4 10280396477
noncomputable def c2491tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccff33c0c3c33f0cf3c3ff000c3c30fcc0c0c
noncomputable def c2491tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334ff13034f0d03c70f1f0c4f31fcc4cf1
noncomputable def c2491tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c2491tll c2491tlr
noncomputable def c2491trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ec0fb332c3cb3f2c0c8c323f37fcd00cbc32
noncomputable def c2491trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0fcff800ff0fb33ec3fb00f
noncomputable def c2491tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2491trl c2491trr
noncomputable def c2491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2491tl c2491tr
noncomputable def c2491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2491t⟩
theorem c2491tll_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491tll.values = true := by
  decide +kernel
theorem c2491tlr_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491tlr.values = true := by
  decide +kernel
theorem c2491tl_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c2491tll c2491tlr (by decide +kernel) c2491tll_closed c2491tlr_closed
theorem c2491trl_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491trl.values = true := by
  decide +kernel
theorem c2491trr_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491trr.values = true := by
  decide +kernel
theorem c2491tr_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2491trl c2491trr (by decide +kernel) c2491trl_closed c2491trr_closed
theorem c2491t_closed : every (GhostNGram.checkLocal c2491M c2491S 1) c2491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2491tl c2491tr (by decide +kernel) c2491tl_closed c2491tr_closed
noncomputable def c2491 : VerifiedNonhalting4 := ⟨c2491M,
  GhostNGram.check_neverHalts c2491M c2491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2491t_closed)⟩
noncomputable def c2492M : Machine 4 := unpackMachine4 10283596477
noncomputable def c2492tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f31f0c4f31ff33f0cf330c31f033ff03033f3000c3c30f3c0f0c
noncomputable def c2492tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3032ff34032f337f0d3334fcdf037ff13037cf1c3c4cf13fc4f0d
noncomputable def c2492tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2492tll c2492tlr
noncomputable def c2492trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333e30fbc3e00f8ff2ffcb03ef3cb0f233c8f32f0cb332fccb3f2
noncomputable def c2492trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0ff03f00f303c30ffffb3fe3ff8cfefcfb0fef3f800f
noncomputable def c2492tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c2492trl c2492trr
noncomputable def c2492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2492tl c2492tr
noncomputable def c2492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2492t⟩
theorem c2492tll_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492tll.values = true := by
  decide +kernel
theorem c2492tlr_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492tlr.values = true := by
  decide +kernel
theorem c2492tl_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2492tll c2492tlr (by decide +kernel) c2492tll_closed c2492tlr_closed
theorem c2492trl_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492trl.values = true := by
  decide +kernel
theorem c2492trr_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492trr.values = true := by
  decide +kernel
theorem c2492tr_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c2492trl c2492trr (by decide +kernel) c2492trl_closed c2492trr_closed
theorem c2492t_closed : every (GhostNGram.checkLocal c2492M c2492S 1) c2492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2492tl c2492tr (by decide +kernel) c2492tl_closed c2492tr_closed
noncomputable def c2492 : VerifiedNonhalting4 := ⟨c2492M,
  GhostNGram.check_neverHalts c2492M c2492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2492t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
