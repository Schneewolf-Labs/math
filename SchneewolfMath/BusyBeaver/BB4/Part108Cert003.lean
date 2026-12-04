import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part108
noncomputable def c403M : Machine 4 := unpackMachine4 15406705077
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc30403df0f7001f004c3c00c3c3000040c1
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcffefffbc3ff3f83fe03cb0f233fb3fe
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 21806705077
noncomputable def c404tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf23fff4f03203ff433fd3cff43ffd000f43ffc00304303c000c3f0300cff0f0fd
noncomputable def c404tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcffff3cffff0ff0cffff3fffc0fc3ffe3fff8f3fe3c3f833fe03ff8f0ff
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c404t⟩
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tl.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tr.values = true := by
  decide +kernel
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 2) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 23086705077
noncomputable def c405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff3ff80f20ffbffef3f403d33f4c3c00c3c300307c32
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c405t⟩
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  decide +kernel
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 2622705077
noncomputable def c406tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc1000f433fc3cff3f3fcfc0f0f0fc000c3f0300c0f3f0fc
noncomputable def c406tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf23c3cbc3fd3c0cbf032fc3f403fd303f7c0fd3c3f4c3fd
noncomputable def c406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c406tll c406tlr
noncomputable def c406trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fe0cffbfff2fc0f8f0fe03fc83ff20cfc8f3f2fcfc8fff2
noncomputable def c406trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c0fcf0ff3cffcf0cf3cf3cffcff8f0cffc33ff3cf
noncomputable def c406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62462) c406trl c406trr
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c406t⟩
theorem c406tll_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tll.values = true := by
  decide +kernel
theorem c406tlr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tlr.values = true := by
  decide +kernel
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c406tll c406tlr (by decide +kernel) c406tll_closed c406tlr_closed
theorem c406trl_closed : every (GhostNGram.checkLocal c406M c406S 2) c406trl.values = true := by
  decide +kernel
theorem c406trr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406trr.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 2) c406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62462) c406trl c406trr (by decide +kernel) c406trl_closed c406trr_closed
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 2) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 7742705077
noncomputable def c407tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcf3ff3cfccf00f3c0fcf3f03c0ccf00f30000c3f0300c0f0f33c
noncomputable def c407tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3f4f032000f40f3d3c3f7fffc00307f3fcfc3f0f3fc3fff00cc1
noncomputable def c407tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c407tll c407tlr
noncomputable def c407trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0fbf0fe0ffc8fff2fffc833f23cfcbf0f2003c8f0f2033cbf3f2
noncomputable def c407trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3ff3cf03f3c3fcf3c33ff0cf3cffbf3feffff8f3cf
noncomputable def c407tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c407trl c407trr
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c407t⟩
theorem c407tll_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tll.values = true := by
  decide +kernel
theorem c407tlr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tlr.values = true := by
  decide +kernel
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c407tll c407tlr (by decide +kernel) c407tll_closed c407tlr_closed
theorem c407trl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trl.values = true := by
  decide +kernel
theorem c407trr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407trr.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c407trl c407trr (by decide +kernel) c407trl_closed c407trr_closed
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 2) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 9022705077
noncomputable def c408tlll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 15 0x48e2de2b52d40ec5bbb5ce6bad00048e0018f52d40ec5ba35ce6bad27a5b20018f9a8c0e6dba35ce6bad039b6eed739aeb400003b95b018971bc39e000002a2c00003b95b00d8f27950e0000006000000000000018006930e0000006000000680000098906b16e000038674
noncomputable def c408tllr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 15 0xd26000031e1d000002b7e6020040000800000120d000002b7e4020046b16eba5c487540000000000c2004000003d098080100006c4ab418d300001a0ced0634c00006bcab418d31bc39e3d1ae4b2c9e96c9d4d266bb27a5b3553499aec6f0e7c976b92cb06b16e005bc8754
noncomputable def c408tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 80208013775572) c408tlll c408tllr
noncomputable def c408tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 15 0x4642de2b6afd00358ae97115b740043c2de2b6afd001cdae97115b7400762005bc56dd003588016f15b7400762ba5c456dd000024456fd9184000080c7a16461000023c56fd918400008f15bf3c4100000395b00787400000e56c02e35000024456fcf104004640018f6a85
noncomputable def c408tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 15 0x18b78600000160e000002d803c380800000b60170e0200349800000380a1cf4a0cea69365873d2a6aa9a4d961cf2a000000e02000023cab429c746b16f25dae730d00002033b429c746b16e3d1ae730d001194b88adabf43b16e3d1ae730d0ec5bc976b9cc340000912ad0a71d
noncomputable def c408tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 74573016689405) c408tlrl c408tlrr
noncomputable def c408tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 152263256432647709) c408tll c408tlr
noncomputable def c408trll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 15 0x21cf4a9a4bbb2ba091d4ae9712aaba1cf4a0c7a3b2ba6f0e7d54d25da5800009115b58e7a6f0e79d4d25da5824752005bcaaae00003cb88adf9b80001a0018f424e6f0e780063d195824752000033a3e000001da14c684800001568531a124b66680000ce8f800008f15b58e7a
noncomputable def c408trlr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 15 0x18b7860000b9ef236debc976ba5b998b7af25dae96e636deb8f46ba5b9800762ed7395ade00358bb5ce56b798b7ae3d1ae96e6001d8a35ce56b7800008f15b58eca000024456d63b280001b2e22b7ec6000068b78adfb180000f2e22b7ec600002031ed63b2800d628d7395ade
noncomputable def c408trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 974390001350) c408trll c408trlr
noncomputable def c408trrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 15 0x48e2de55a0a7000004456fcc0dc0048e0019da0a700000031e84c0dc00000f15bf201f000004456fc807c00000f15bf3037003588b7955bd092d99a9aaa6ab2600358800675bd098b786ed74b9f12001d8ae72b5bc098b7868d74b9f124b666833a9aac9800d632e2556f42
noncomputable def c408trrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 15 0x6b16eed74b895f0e6dbbb5d2e257c3b16eed74b895f0ec5ba35d2e257d8b7869a4bb5d3f0e6dba35d2e257c6b16e8d74b895f9e96cd54d5534de7a5b20019d4d379e96c9d4d5534dc3b16e0000b790f00003ae72b6031c0001ab9cad80c71ac5b80002de43d8b7860c7a35d3f
noncomputable def c408trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 80208016548007) c408trrl c408trrr
noncomputable def c408tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 126906027306754) c408trl c408trr
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 596498) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 33 3 7 0x12e25516f2ad54d54ea6ab12ad079568033b41dae968d74baa9a49d4d2574b88e56c088adfbc56fc00b789a4bb76b9ca35ce64bb5c3d1ae5ce56cb88ac5bc569aaa606753031e8c18f420019d000c780002c0000600000), (unpackWindows 17 3 7 0x13d2d96f0e780091d8b786358b70ec5b8736dc00d62003b1873d2800e6e1cf2a006930000680001c0000800000), c408t⟩
theorem c408tlll_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tlll.values = true := by
  decide +kernel
theorem c408tllr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tllr.values = true := by
  decide +kernel
theorem c408tll_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 80208013775572) c408tlll c408tllr (by decide +kernel) c408tlll_closed c408tllr_closed
theorem c408tlrl_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tlrl.values = true := by
  decide +kernel
theorem c408tlrr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tlrr.values = true := by
  decide +kernel
theorem c408tlr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 74573016689405) c408tlrl c408tlrr (by decide +kernel) c408tlrl_closed c408tlrr_closed
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 152263256432647709) c408tll c408tlr (by decide +kernel) c408tll_closed c408tlr_closed
theorem c408trll_closed : every (GhostNGram.checkLocal c408M c408S 2) c408trll.values = true := by
  decide +kernel
theorem c408trlr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408trlr.values = true := by
  decide +kernel
theorem c408trl_closed : every (GhostNGram.checkLocal c408M c408S 2) c408trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 974390001350) c408trll c408trlr (by decide +kernel) c408trll_closed c408trlr_closed
theorem c408trrl_closed : every (GhostNGram.checkLocal c408M c408S 2) c408trrl.values = true := by
  decide +kernel
theorem c408trrr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408trrr.values = true := by
  decide +kernel
theorem c408trr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 80208016548007) c408trrl c408trrr (by decide +kernel) c408trrl_closed c408trrr_closed
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 2) c408tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 126906027306754) c408trl c408trr (by decide +kernel) c408trl_closed c408trr_closed
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 2) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 596498) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 14142705077
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f032fc3f4f032000f7f3fc00304f0fd0cff0f0fcfc3f0303c000c3f030fc0f0f3fc
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcfffffcffc33ff3cffc0fff3c3fcf3fefcffbf0fefc0f8f0fe0cffbf0ff
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 2) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 16702705077
noncomputable def c410t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcf032003c833fe00304003d000c3f0300c0f0f0fd
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c410t⟩
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 2) c410t.values = true := by
  decide +kernel
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 20542705077
noncomputable def c411tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f403fd003040fc1000f433fc03ff00ff0000c3f0300c0f03ffc
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff0fffc3ffe3fff833ff3c3f833fe3c0c800f203fc8f3fe
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c411t⟩
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tl.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 2) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 21822705077
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff40fc1000f4f0fd0cff03ffc000c3f0300c0f000c1
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcfffe0cffc0fff3c3f833fe3c0c800f203fc8f3fe
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 2) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 1473905097
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3dc0f4cc103070c1f307c3c33f0c3000c303030f3cfc
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00fc0fcfc8ff2ffc8cf2f3c80f2c3f7032c3c83f2
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 2753905097
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf700103070c133f3cfc00c0c3030f0001
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cff2ffcbc03c3c83f2c3f703203cb3f2
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 4033905097
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4cfc00c0c3030f3cfc
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3fcbff2f00c3f2c0c80f2c3cb3f2
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 5313905097
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c100f40fd33f3cfc00c0c3030f00c1
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fff2c00fc030fcb3f2c0c80f2c3c8ff2
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 7873905097
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c1c30403df0f0cfc00c0c3030f3cfc
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3fcbff2f00c3f2c0c80f2c3cb3f2
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 11713905097
noncomputable def c418tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303203cb0fd00f40fd00cbcfc0304c3c00c0c3033f30c1
noncomputable def c418tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff00c00fc03c003c00cff20fcb3f2ffc8c03
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c418t⟩
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tl.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tr.values = true := by
  decide +kernel
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 15553905097
noncomputable def c419tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c100f7001f0040c133f3cfc00c0c3030f0001
noncomputable def c419tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcff2ffcbc03c3c83f2c3f703203cb3f2
noncomputable def c419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c419tl c419tr
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c419t⟩
theorem c419tl_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tl.values = true := by
  decide +kernel
theorem c419tr_closed : every (GhostNGram.checkLocal c419M c419S 1) c419tr.values = true := by
  decide +kernel
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c419tl c419tr (by decide +kernel) c419tl_closed c419tr_closed
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 18113905097
noncomputable def c420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4cfc00c0c3030f3cfc
noncomputable def c420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3fcbff2f00c3f2c0c80f2c3cb3f2
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c420t⟩
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tl.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tr.values = true := by
  decide +kernel
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 20673905097
noncomputable def c421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4cfc00c0c3030f3cfc
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3fcbff2f00c3f2c0c80f2c3cb3f2
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c421t⟩
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tl.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 469105097
noncomputable def c422t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0fcc30338f3d03cbc0330f40c100f4c3c00c03303cf033d
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c422t⟩
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  decide +kernel
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 472305097
noncomputable def c423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330f40f203380c100c0c3c0c0403d
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c423t⟩
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  decide +kernel
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 478705097
noncomputable def c424t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30c303fc0c0ce3cf40f2f00cc3d030403d000403030f0f3c0c0433d
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c424t⟩
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  decide +kernel
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 491505097
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc3d33f7cfd030403d00c3c3030f0c3d
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030ff8ffefff8cfe30fbc3e03fbcfe
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 533105097
noncomputable def c426t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c00e3038c03030403d00c003c30f00f2
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c426t⟩
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  decide +kernel
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 536305097
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c0e030403030f003d
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 555505097
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8cfdf3f40c100c3c3030f003d
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cffefffbcfe30fbc3e33f83fe
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 4417905097
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c100f40fd33f3cfc00c0c3030f00c1
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fffcbc03303f3f203cb0f20fc8ff2
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 8257905097
noncomputable def c430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc03f00c00f030403d00c003c30f00f2
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c430t⟩
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  decide +kernel
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 9537905097
noncomputable def c431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03cbc03030403030f003d
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c431t⟩
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  decide +kernel
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 21057905097
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f2f00c0c100c0c3c03f003d
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 744305097
noncomputable def c433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc3303c83fe3ff803d33f4c3c00c3c300307cfd
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c433t⟩
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  decide +kernel
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 747505097
noncomputable def c434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccffefffbcfef0f8cfe0ffbc3233f7cfd0304030f0c0c3c00f40f2
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c434t⟩
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  decide +kernel
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 853105097
noncomputable def c435tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0fd00304003d3fcf00f3c0fcf3ff3c3ccf3f03c0ccf0303c000c3f0303c0f3f33c
noncomputable def c435tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f30cfccf3f33c3ccf033fc0cff0f33cf3bf0ce0cf3bf00efc0c800f23c33bf3ce
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c435t⟩
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tl.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tr.values = true := by
  decide +kernel
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 2) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 856305097
noncomputable def c436tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x3100400076233956c0004d88ce55b001130db9155c0000000000c015247000003000004c000054b004130db9155c
noncomputable def c436tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x188ce6d34041e0db9173500002435c4104000062339b1d0001000002c34000090d710114d52400036c74011e0db91735
noncomputable def c436tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2430010369) c436tlll c436tllr
noncomputable def c436tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1135586188e1401d5618623850135586188e1444d50d8623850075436188e1404d50d8623854135436188e1444d50036238500041b90d79c404d5003623850104c36e43554001062339b4d0004c36e4355401130db90d5500011b90d79c504d500362385
noncomputable def c436tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 18827418445) c436tll c436tlr
noncomputable def c436trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x2339b4d0844d50036e4264135400db909800008ce6d3124d52400001c0800008ce6c70200000000b4c4804d50036e426
noncomputable def c436trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x44d8623395800076188ce560004d8623395801130d88ce5600011b90d713800106e435c4e0004c3623395804130d88ce56
noncomputable def c436trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1849908302) c436trll c436trlr
noncomputable def c436trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x4135400db864c04d56188e13b1135400db864c04d50d88e13b013540000240c01d50d88e13b00755862384ec75616186188e1d5843618623935610d86188e1d58400d8623935610000d86e00011b9174de800106e45d37a4d58400d8623935616186188e
noncomputable def c436tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 4481287245398) c436trl c436trr
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 286789487436677) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0x36e46188c36230036d86180d86000d862339b90d0000c0000), (unpackWindows 12 3 6 0x4135444d50135401d50104c01130004c00104d5240007000100000), c436t⟩
theorem c436tlll_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tlll.values = true := by
  decide +kernel
theorem c436tllr_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tllr.values = true := by
  decide +kernel
theorem c436tll_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2430010369) c436tlll c436tllr (by decide +kernel) c436tlll_closed c436tllr_closed
theorem c436tlr_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tlr.values = true := by
  decide +kernel
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 18827418445) c436tll c436tlr (by decide +kernel) c436tll_closed c436tlr_closed
theorem c436trll_closed : every (GhostNGram.checkLocal c436M c436S 2) c436trll.values = true := by
  decide +kernel
theorem c436trlr_closed : every (GhostNGram.checkLocal c436M c436S 2) c436trlr.values = true := by
  decide +kernel
theorem c436trl_closed : every (GhostNGram.checkLocal c436M c436S 2) c436trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1849908302) c436trll c436trlr (by decide +kernel) c436trll_closed c436trlr_closed
theorem c436trr_closed : every (GhostNGram.checkLocal c436M c436S 2) c436trr.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 4481287245398) c436trl c436trr (by decide +kernel) c436trl_closed c436trr_closed
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 2) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 286789487436677) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 872305097
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef0cc3fef0c80f23ff803d33f4c3c00c3c300307cfd
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 875505097
noncomputable def c438t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccffefffbcfef0f8cfe0ffbc3233f7cfd0304030f0c0c3c00f40f2
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c438t⟩
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  decide +kernel
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 4865905097
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03070c100f4cfc00c0c3030f3cfc
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3fcbff2f0cc3f2c0c80f2c3cb3f2
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 12545905097
noncomputable def c440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f00cc0f20fcbc3300f40c10f04c3c00c00f033f00fd
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c440t⟩
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  decide +kernel
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 25345905097
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43c100f40fd33f0ffc00c03f030f00c1
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0fcbc330fcccff
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 1109105097
noncomputable def c442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf30f38ffd03cbc330cf40c100f4c3c00c03303cf0cfd
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c442t⟩
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  decide +kernel
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 1118705097
noncomputable def c443t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3fccfcf3f0cc0f20f3833333f403d0cf4f3c00c0c3c0304ffd
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c443t⟩
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  decide +kernel
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 1128305097
noncomputable def c444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cc0f20ff803d00c0c3c0304cfd
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c444t⟩
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  decide +kernel
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 1131505097
noncomputable def c445t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccffefffbcfef0f8cfe0ffbc3233f7cfd0304030f0c0c3c00f40f2
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c445t⟩
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  decide +kernel
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 1173105097
noncomputable def c446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2030403d0cf433c00c033030f0f3c
noncomputable def c446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcff330f38fcef0cccf3
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c446t⟩
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tl.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tr.values = true := by
  decide +kernel
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 1176305097
noncomputable def c447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc333338fcefccc03d0cf4f3c00c0c3c03040f2
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c447t⟩
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  decide +kernel
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 1195505097
noncomputable def c448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccffefffbcfef0f8cfe0ffbc3233f7cfd0304030f0c0c3c00f40f2
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c448t⟩
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  decide +kernel
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 8897905097
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2030403d0cf433c00c033030f0f3c
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3cff3fccccf3f3cfff3
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 10177905097
noncomputable def c450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fcf3f0cff33ffcc03d0cf4f3c00c0c3c03040f2
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c450t⟩
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  decide +kernel
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 21697905097
noncomputable def c451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc0f2f0cc0c100c0c3c0ff003d
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c451t⟩
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  decide +kernel
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 5313905197
noncomputable def c452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf000c0f20fc800f03f40c100f4c3c00c0c3033f0032
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c452t⟩
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  decide +kernel
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 18113905197
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c83f2c0c80fdc3f40f2c307cfc0304c3c00c0c3033f003d
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffc3f03ffc033fcbff230ff0ff
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 18305905197
noncomputable def c454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0330fc03d00c0c3c03040f2
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c454t⟩
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  decide +kernel
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 18945905197
noncomputable def c455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3ffc3300f40f2f3f003030f0cfc0304c3f
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c455t⟩
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  decide +kernel
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 5838864817
noncomputable def c456t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf0f383f2033803333f4c3d03f40c100c0c3000f40f2
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c456t⟩
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  decide +kernel
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 14094864877
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd03f403d30f70fd03070013004c0c00c0c3000070c1
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3fcfce0f3b3ce00fcff203383f203cb0f2cfcb0ce
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 14094865077
noncomputable def c458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3233f7cfd03f403d30f70fd0307001f004c3c00c0c3000070c1
noncomputable def c458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffff3b3ce3f3803fc33bff2033b3f2c3c83f23fc83ce
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c458t⟩
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tl.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tr.values = true := by
  decide +kernel
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 18638864817
noncomputable def c459tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20338cfdf3f40f2c30403d00c3c300304c3d
noncomputable def c459tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03f30fc0ffff38c330f3b3ce3f3bc33
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c459t⟩
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tl.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tr.values = true := by
  decide +kernel
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 222864817
noncomputable def c460t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30303c80ce00f40300304c3d
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c460t⟩
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  decide +kernel
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 1566864817
noncomputable def c461t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0338303030cc3d00c00c100f40f2
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c461t⟩
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  decide +kernel
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 542864817
noncomputable def c462tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2966c9d2b39001a00022b4f66c9d2b396d9b274ace4003c9d2b21000000006000000003201000800016340038232b21
noncomputable def c462tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa5a808cace4f6a0232b396da808cace5b668232b396da9274ace696a49d2b393d9a08cace69668232b39
noncomputable def c462tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1059323718457) c462tlll c462tllr
noncomputable def c462tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb52ce93a92407b3a4ea49b36ce93a925b6a00008c56d9a000231696680008c53da8000231696a00008c5
noncomputable def c462tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2da480003a4838200011920e0acdb0011a49b36d193a926d4b464ea4901ec0046926d4b0011a49
noncomputable def c462tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33091283529) c462tlrl c462tlrr
noncomputable def c462tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1058306787525) c462tll c462tlr
noncomputable def c462trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7b0011936b36d193a4dad4b464e936000000464dad4b3a4e9360001193a47807b3a4e936b36ce93a4d807b464e936
noncomputable def c462trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1ec0045b4acdb464e6d2b52d1939b4ad4b3a4e6d2b52c00464d807b3a4e6d2b36ce939b4807b464e6d2
noncomputable def c462trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3082444413238) c462trll c462trlr
noncomputable def c462trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3da92749d6db66c9d275ba59b2749d6c003c9d275bb52c0045b4800049d2403000008c900cf66c9d275b
noncomputable def c462trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa5a808c9d6cf6a023275b6da808c9d6db66823275ba5a92749d6c003823275b3d9a08c9d6e966823275b
noncomputable def c462trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1883957438299) c462trrl c462trrr
noncomputable def c462tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3082444412626) c462trl c462trr
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61139230) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x11949d200231939d270000), (unpackWindows 11 3 5 0x16a5acdb00f6a5a8db50f6a52cd6d9a7b340038000), c462t⟩
theorem c462tlll_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tlll.values = true := by
  decide +kernel
theorem c462tllr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tllr.values = true := by
  decide +kernel
theorem c462tll_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1059323718457) c462tlll c462tllr (by decide +kernel) c462tlll_closed c462tllr_closed
theorem c462tlrl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tlrl.values = true := by
  decide +kernel
theorem c462tlrr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tlrr.values = true := by
  decide +kernel
theorem c462tlr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33091283529) c462tlrl c462tlrr (by decide +kernel) c462tlrl_closed c462tlrr_closed
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1058306787525) c462tll c462tlr (by decide +kernel) c462tll_closed c462tlr_closed
theorem c462trll_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trll.values = true := by
  decide +kernel
theorem c462trlr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trlr.values = true := by
  decide +kernel
theorem c462trl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3082444413238) c462trll c462trlr (by decide +kernel) c462trll_closed c462trlr_closed
theorem c462trrl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trrl.values = true := by
  decide +kernel
theorem c462trrr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trrr.values = true := by
  decide +kernel
theorem c462trr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1883957438299) c462trrl c462trrr (by decide +kernel) c462trrl_closed c462trrr_closed
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3082444412626) c462trl c462trr (by decide +kernel) c462trl_closed c462trr_closed
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 2) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61139230) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 8478864817
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4c3df0f403d00c00c1330703d
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccce0ccccf23cf7f3d03c80ce
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13117) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 1) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13117) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 21278864817
noncomputable def c464tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3f7f3d03f733df0f433d3cf703d3f0403d330403003c00c10f04c3d
noncomputable def c464tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3f383333338ff203383ce33cbffd03cb3fdf3f43fd3ff43f2
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c464t⟩
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tl.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tr.values = true := by
  decide +kernel
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 8542864817
noncomputable def c465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc30f03380f233c8cce3cf7c3d0cf403d00c00c130f7f3d
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c465t⟩
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  decide +kernel
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 21342864817
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f7f3d0cf4f3d03f403d30f40c100c00f00f07c3d
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc33f33383ce3f383f23fc80f23ff7ffd33c80ce
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 5870864817
noncomputable def c467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f203c8cfdf3f70f203f403d30f40c100c0c30c3070fd
noncomputable def c467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33f00f00cf033303f3fe3ffb0feffc80fe0ffbffe
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c467t⟩
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tl.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tr.values = true := by
  decide +kernel
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 14126864877
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc30403d30f70013007c0c00c3c3000040c1
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcffefff8c3fc3f83fe03cb0f203fb3fe
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 14126865077
noncomputable def c469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc30403d30f7001f007c3c00c3c3000040c1
noncomputable def c469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcffefff8c3fc3f83fe03cb0f203fb3fe
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c469t⟩
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tl.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 1) c469tr.values = true := by
  decide +kernel
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 18670864817
noncomputable def c470tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8cfdf3f403d00c3c300304c3d
noncomputable def c470tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc330ff8ffefff8c3f
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c470t⟩
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tl.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 1) c470tr.values = true := by
  decide +kernel
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 126864877
noncomputable def c471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d30f4c0103070c1c33000100c000c0333001
noncomputable def c471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0f0c30f0f3c303fb0fe03cb0f200f80c3
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c471t⟩
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tl.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tr.values = true := by
  decide +kernel
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 126865057
noncomputable def c472t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0f203f803d00c00fc0304c3d
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c472t⟩
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  decide +kernel
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 8254864817
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3dfcf433d30f7c3dccf4fc100f40c100c0330330703d
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c3cf03f8cfe3ff80f233cbffdf3f73fd0cc8ff2
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 21054864817
noncomputable def c474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd03f4c3df0f70fd00f43c13f040c100c03f0330703d
noncomputable def c474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c3ff0ff80fe33f8ffe0fc80f233cbffdcff4ffd0cc8ff2
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c474t⟩
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tl.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tr.values = true := by
  decide +kernel
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 766864837
noncomputable def c475t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcf3f33fcf0fec3c80fe0fccc3dc30403df330030c030ccc03040f2
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c475t⟩
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  decide +kernel
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 766864877
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d30f4c0103070c1f33000100c3c0c3333001
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcfcf30fcf3f303fb0fe03cb0f2c0f8cf3
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 1) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 1679024817
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c8c0f2303f7003d003f7c0fdf030400c1303043030000c30030cc0c0003d
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00ff003ff0ce0c338f0ce3000ff3f20c03b33f200fc833f23cfcb300e
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 2) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 14479024817
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc8c0fdf03f400f200304003d000c03030cc0c000fd
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03ffc338c003300fc30ce3cfcbf3f20c038f0ce
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 2) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 8271024817
noncomputable def c479t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f003300c0f200c00c100f4c0e
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c479t⟩
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  decide +kernel
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 14671024817
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f20cfc8c0fdf03f400f200304003d000c03030cc0c000fd
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00fc3003000fcc03f3c33bf0cefcfc8300e0c338c003
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 2) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 21071024817
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c803d03f43fd3fc00c100c00f033c03c1
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff00ff03fc3ff0033038cce3f38c03
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 1999024817
noncomputable def c482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f203f70fd03cb0c100c0c30030403d
noncomputable def c482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fccec0ccc0ecfc8ff2ffc8cce
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c482t⟩
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tl.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tr.values = true := by
  decide +kernel
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 3279024817
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf200f40fdc3f40c100c0c3000070c1
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bccec0cfff20fcb3f23fc8c0e
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 4559024817
noncomputable def c484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cb0fd00c8c32c30403d00c0c3003040fd
noncomputable def c484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cccef33b0333fcbff2c3c83f2cfc8c0e
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c484t⟩
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tl.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tr.values = true := by
  decide +kernel
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 5839024817
noncomputable def c485tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f203f70fd03cb0c100c0c30030403d
noncomputable def c485tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ff338033c0ccc0ecfc8ff2ffc8cce
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c485t⟩
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tl.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 1) c485tr.values = true := by
  decide +kernel
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 1) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 9679024817
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f40c1c30403dc004c0100c0c300007c01
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cccef33b0333fcbff2c3c83f2cfc8c0e
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 10959024817
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb0fd30cbc32c30403d00c0c3003040fd
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bccec0cfff20fcb3f23fc8c0e
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 12239024817
noncomputable def c488tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf7ff003070c133c3cf000c0c30f0c0ff0
noncomputable def c488tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbffd03cb0f20ff73fdc3f4cfdf3f4ffd
noncomputable def c488tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c488tll c488tlr
noncomputable def c488trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cf3ce3f3bfce333bcce3fcbff230383ce
noncomputable def c488trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cf3ccff33f0cc333cccf00f
noncomputable def c488tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c488trl c488trr
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c488t⟩
theorem c488tll_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tll.values = true := by
  decide +kernel
theorem c488tlr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tlr.values = true := by
  decide +kernel
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c488tll c488tlr (by decide +kernel) c488tll_closed c488tlr_closed
theorem c488trl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488trl.values = true := by
  decide +kernel
theorem c488trr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488trr.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c488trl c488trr (by decide +kernel) c488trl_closed c488trr_closed
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 14799024817
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f203f70fd03cb0c100c0c30030403d
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffccec0ccc0ecfc8ff2ffc8cce
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 16079024817
noncomputable def c490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70c100f40fdc004c0100c0c3000040c1
noncomputable def c490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcccef33b0333fcbff2c3c83f2cfc8c0e
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c490t⟩
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tl.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tr.values = true := by
  decide +kernel
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 17359024817
noncomputable def c491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb0fd30cbc32c30403d00c0c3003040fd
noncomputable def c491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bccec0cfff20fcb3f23fc8c0e
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c491t⟩
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tl.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tr.values = true := by
  decide +kernel
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 18639024817
noncomputable def c492tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f203c8cfdf3f70f203f70c100f7c3000c0c3003070fd
noncomputable def c492tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffc0fcc33f0ccc3fff3b3ce3f3bcce3038cce0f3b033
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c492t⟩
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tl.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tr.values = true := by
  decide +kernel
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 21199024817
noncomputable def c493tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304ff0ffc00c1f3c03f000c0c3033c33f0
noncomputable def c493tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3f43fdcff403dcf04fc1ff040fd
noncomputable def c493tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c493tll c493tlr
noncomputable def c493trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cceffc8c0e333b3f203cb0f20fc8ff2
noncomputable def c493trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff033cf38fceff3b03f
noncomputable def c493tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c493trl c493trr
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c493t⟩
theorem c493tll_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tll.values = true := by
  decide +kernel
theorem c493tlr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tlr.values = true := by
  decide +kernel
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c493tll c493tlr (by decide +kernel) c493tll_closed c493tlr_closed
theorem c493trl_closed : every (GhostNGram.checkLocal c493M c493S 1) c493trl.values = true := by
  decide +kernel
theorem c493trr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493trr.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c493trl c493trr (by decide +kernel) c493trl_closed c493trr_closed
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 22479024817
noncomputable def c494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2c0f40fdc3f4cc1f3040c100c0c30c30403d
noncomputable def c494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c0ffc0e333bcce3fcbff2f3c83f2cfc8c0e
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c494t⟩
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tl.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tr.values = true := by
  decide +kernel
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part108
