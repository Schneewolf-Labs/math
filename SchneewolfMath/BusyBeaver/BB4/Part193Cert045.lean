import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c4748M : Machine 4 := unpackMachine4 3845095497
noncomputable def c4748tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x5899d30000dd8cc1b60a540003763300006d80dd8cf7ca1625b6037633df280001d30000dd8cc16258280000003000000070000034c5274cc1c0000003000000000000000c0074cc1c0000003002953070000000c0000000037633db1c
noncomputable def c4748tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x31625800000384a400001c00dd8cf4d0074cc000003747499d33000000dd1d60a54c0000037474c58941d8cf7d3944cc5890dd8cf6e7104cc5800037498c25b60a00000355d0c5899c00000d3840000107633df4e5000000000000c501
noncomputable def c4748tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 30824258728940916) c4748tll c4748tlr
noncomputable def c4748trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 12 0x2504cc00376358f93316240003867620000000000c51c08c58960000000a0e0104cc00376358f801d3300000007022674cc0000001c0800006dd8cf7e56101b60a0037633d5496d82800dd8cf5531625b7633df9585829530000000702
noncomputable def c4748trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 11 0x104c37633cc7f5894130dd8cf31fc00006c00dd8d83f31625b00376360fd33162400000d8770001d3000000303d62674c000000c0f4cc5898cf7e541b8001b60000374a8e5896d80000dd2a39b60a54000000c0f
noncomputable def c4748tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 151363604590) c4748trl c4748trr
noncomputable def c4748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 889629976550756173) c4748tl c4748tr
noncomputable def c4748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 4 6 0x37637633df0000dd0dd8cf000003000000), (unpackWindows 24 4 6 0x31626731625b00001b5896d80006d83162584133166d82955899d35894130004130001d331625000001060a54c2674cc2504cc0104cc0074cc25b60a01b60a4cc589000007000000), c4748t⟩
theorem c4748tll_closed : every (GhostNGram.checkLocal c4748M c4748S 3) c4748tll.values = true := by
  decide +kernel
theorem c4748tlr_closed : every (GhostNGram.checkLocal c4748M c4748S 3) c4748tlr.values = true := by
  decide +kernel
theorem c4748tl_closed : every (GhostNGram.checkLocal c4748M c4748S 3) c4748tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 30824258728940916) c4748tll c4748tlr (by decide +kernel) c4748tll_closed c4748tlr_closed
theorem c4748trl_closed : every (GhostNGram.checkLocal c4748M c4748S 3) c4748trl.values = true := by
  decide +kernel
theorem c4748trr_closed : every (GhostNGram.checkLocal c4748M c4748S 3) c4748trr.values = true := by
  decide +kernel
theorem c4748tr_closed : every (GhostNGram.checkLocal c4748M c4748S 3) c4748tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 151363604590) c4748trl c4748trr (by decide +kernel) c4748trl_closed c4748trr_closed
theorem c4748t_closed : every (GhostNGram.checkLocal c4748M c4748S 3) c4748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 889629976550756173) c4748tl c4748tr (by decide +kernel) c4748tl_closed c4748tr_closed
noncomputable def c4748 : VerifiedNonhalting4 := ⟨c4748M,
  GhostNGram.check_neverHalts c4748M c4748S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4748t_closed)⟩
noncomputable def c4749M : Machine 4 := unpackMachine4 3848295497
noncomputable def c4749tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1d3315249858074cc5c926160000017855850001d30037e3300001c9855850074cc2492616000001f8cf7470000785f0d3140001e15614c5000005617c3000000000000c013307000003000001c00034c50075a0035e128
noncomputable def c4749tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1d68a0000d77d4cc609249261400070df8cf4d0074d526194c401d35c9865310007435e195a474cc0000df1d0000215617c74000085f0c5011d33035c9858000000000c501000021561140401d324986531
noncomputable def c4749tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 128421758919008) c4749tll c4749tlr
noncomputable def c4749trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x31470200001f0c51c0800100d785595007415261565401d05c9855951d33000001c0933185e1549854cc6000d7261533180d7249854cc61724926153318855249854cc609855261401d024985595
noncomputable def c4749trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1d326154c870074d7855321c01d35617cc0f01d6800df2a3801d300000c0f0007437e368fc74cc0d78585600001786541d874cc549858560001c9865413874cc249858561d3317261615874cc8558587e
noncomputable def c4749tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1443972866) c4749trl c4749trr
noncomputable def c4749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 337654567815557) c4749tl c4749tr
noncomputable def c4749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 6 0x37e30d78615615c985526124985585f0037c00d75e15498550d72615495c92552492492617c30000c0000), (unpackWindows 6 3 6 0x74075a0074c74cc0001c0000), c4749t⟩
theorem c4749tll_closed : every (GhostNGram.checkLocal c4749M c4749S 2) c4749tll.values = true := by
  decide +kernel
theorem c4749tlr_closed : every (GhostNGram.checkLocal c4749M c4749S 2) c4749tlr.values = true := by
  decide +kernel
theorem c4749tl_closed : every (GhostNGram.checkLocal c4749M c4749S 2) c4749tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 128421758919008) c4749tll c4749tlr (by decide +kernel) c4749tll_closed c4749tlr_closed
theorem c4749trl_closed : every (GhostNGram.checkLocal c4749M c4749S 2) c4749trl.values = true := by
  decide +kernel
theorem c4749trr_closed : every (GhostNGram.checkLocal c4749M c4749S 2) c4749trr.values = true := by
  decide +kernel
theorem c4749tr_closed : every (GhostNGram.checkLocal c4749M c4749S 2) c4749tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1443972866) c4749trl c4749trr (by decide +kernel) c4749trl_closed c4749trr_closed
theorem c4749t_closed : every (GhostNGram.checkLocal c4749M c4749S 2) c4749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 337654567815557) c4749tl c4749tr (by decide +kernel) c4749tl_closed c4749tr_closed
noncomputable def c4749 : VerifiedNonhalting4 := ⟨c4749M,
  GhostNGram.check_neverHalts c4749M c4749S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4749t_closed)⟩
noncomputable def c4750M : Machine 4 := unpackMachine4 3851495497
noncomputable def c4750tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0cfcf3f03fccfc0ff000c0c300fc3ff0
noncomputable def c4750tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7ff103f70fd0fc73f1fff00f1c3c4ff1
noncomputable def c4750tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c4750tll c4750tlr
noncomputable def c4750trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc038ff2ffc800ec0c83f23ff7ffd00cb3f2
noncomputable def c4750trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf3f3bfcec3383cecf3bc0f
noncomputable def c4750tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c4750trl c4750trr
noncomputable def c4750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c4750tl c4750tr
noncomputable def c4750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4750t⟩
theorem c4750tll_closed : every (GhostNGram.checkLocal c4750M c4750S 1) c4750tll.values = true := by
  decide +kernel
theorem c4750tlr_closed : every (GhostNGram.checkLocal c4750M c4750S 1) c4750tlr.values = true := by
  decide +kernel
theorem c4750tl_closed : every (GhostNGram.checkLocal c4750M c4750S 1) c4750tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c4750tll c4750tlr (by decide +kernel) c4750tll_closed c4750tlr_closed
theorem c4750trl_closed : every (GhostNGram.checkLocal c4750M c4750S 1) c4750trl.values = true := by
  decide +kernel
theorem c4750trr_closed : every (GhostNGram.checkLocal c4750M c4750S 1) c4750trr.values = true := by
  decide +kernel
theorem c4750tr_closed : every (GhostNGram.checkLocal c4750M c4750S 1) c4750tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c4750trl c4750trr (by decide +kernel) c4750trl_closed c4750trr_closed
theorem c4750t_closed : every (GhostNGram.checkLocal c4750M c4750S 1) c4750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c4750tl c4750tr (by decide +kernel) c4750tl_closed c4750tr_closed
noncomputable def c4750 : VerifiedNonhalting4 := ⟨c4750M,
  GhostNGram.check_neverHalts c4750M c4750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4750t_closed)⟩
noncomputable def c4751M : Machine 4 := unpackMachine4 3861095497
noncomputable def c4751tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1968ca04ef50003b9d002a3ba33200778077ca8002b9823320000000328100017cb6a70003e5a379400010cb6a70000232d18000000000601ea38000180000e000de50077a330ca8
noncomputable def c4751tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2b98664dc00a8ef993701de000143c1592330466056401dd198077a32d50f3bd504660d800000653820000d194e080005d196d5000e3be5af400041196d53bd40000e08ef55d19836
noncomputable def c4751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1046582973) c4751tl c4751tr
noncomputable def c4751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x1df39866e8cc11900ee8cc11968ee8cc11968c0018000), (unpackWindows 5 3 5 0x1501de77a80038000), c4751t⟩
theorem c4751tl_closed : every (GhostNGram.checkLocal c4751M c4751S 2) c4751tl.values = true := by
  decide +kernel
theorem c4751tr_closed : every (GhostNGram.checkLocal c4751M c4751S 2) c4751tr.values = true := by
  decide +kernel
theorem c4751t_closed : every (GhostNGram.checkLocal c4751M c4751S 2) c4751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1046582973) c4751tl c4751tr (by decide +kernel) c4751tl_closed c4751tr_closed
noncomputable def c4751 : VerifiedNonhalting4 := ⟨c4751M,
  GhostNGram.check_neverHalts c4751M c4751S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4751t_closed)⟩
noncomputable def c4752M : Machine 4 := unpackMachine4 3867495497
noncomputable def c4752tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff40ffc003c7c0fd3cfc0fff0000c330303c3c030fc
noncomputable def c4752tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3ccfce3c03c33cf00fc8c0cef00c833320fcc8c3ce
noncomputable def c4752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c4752tl c4752tr
noncomputable def c4752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c4752t⟩
theorem c4752tl_closed : every (GhostNGram.checkLocal c4752M c4752S 2) c4752tl.values = true := by
  decide +kernel
theorem c4752tr_closed : every (GhostNGram.checkLocal c4752M c4752S 2) c4752tr.values = true := by
  decide +kernel
theorem c4752t_closed : every (GhostNGram.checkLocal c4752M c4752S 2) c4752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c4752tl c4752tr (by decide +kernel) c4752tl_closed c4752tr_closed
noncomputable def c4752 : VerifiedNonhalting4 := ⟨c4752M,
  GhostNGram.check_neverHalts c4752M c4752S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4752t_closed)⟩
noncomputable def c4753M : Machine 4 := unpackMachine4 3877095497
noncomputable def c4753tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32813bd4000ee76b2480038dc01de01df6a24988077da8cc92000e3700005f6da9c05657db72922a3800018000000000601ea38000180000e000de525995f6dca4
noncomputable def c4753tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b2c8efb937ccb23bee4de498800050f966401dd3b8077800050f002a3bee4dd315000038200000194e0b3248efb6c5000e3bedaf6b248efb6c53bd40000e0815900774ee
noncomputable def c4753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311307217821) c4753tl c4753tr
noncomputable def c4753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1df601dc0018000), (unpackWindows 13 3 5 0x6659acb2005659902b2926203bd3151deacc9359240038000), c4753t⟩
theorem c4753tl_closed : every (GhostNGram.checkLocal c4753M c4753S 2) c4753tl.values = true := by
  decide +kernel
theorem c4753tr_closed : every (GhostNGram.checkLocal c4753M c4753S 2) c4753tr.values = true := by
  decide +kernel
theorem c4753t_closed : every (GhostNGram.checkLocal c4753M c4753S 2) c4753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311307217821) c4753tl c4753tr (by decide +kernel) c4753tl_closed c4753tr_closed
noncomputable def c4753 : VerifiedNonhalting4 := ⟨c4753M,
  GhostNGram.check_neverHalts c4753M c4753S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4753t_closed)⟩
noncomputable def c4754M : Machine 4 := unpackMachine4 3880295497
noncomputable def c4754tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff33fcc3f0cfcf3f0ff0ffc03f000c0c30cfc00fc
noncomputable def c4754tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f4ff1ffc4c3dc3c43f1fff0c3103c73f1
noncomputable def c4754tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c4754tll c4754tlr
noncomputable def c4754trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff2c0f83f2cfc8ff23ff7ffdf3f43fdcff7032
noncomputable def c4754trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccf3ffbffec3f83fecff8c0f
noncomputable def c4754tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c4754trl c4754trr
noncomputable def c4754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4754tl c4754tr
noncomputable def c4754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4754t⟩
theorem c4754tll_closed : every (GhostNGram.checkLocal c4754M c4754S 1) c4754tll.values = true := by
  decide +kernel
theorem c4754tlr_closed : every (GhostNGram.checkLocal c4754M c4754S 1) c4754tlr.values = true := by
  decide +kernel
theorem c4754tl_closed : every (GhostNGram.checkLocal c4754M c4754S 1) c4754tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c4754tll c4754tlr (by decide +kernel) c4754tll_closed c4754tlr_closed
theorem c4754trl_closed : every (GhostNGram.checkLocal c4754M c4754S 1) c4754trl.values = true := by
  decide +kernel
theorem c4754trr_closed : every (GhostNGram.checkLocal c4754M c4754S 1) c4754trr.values = true := by
  decide +kernel
theorem c4754tr_closed : every (GhostNGram.checkLocal c4754M c4754S 1) c4754tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c4754trl c4754trr (by decide +kernel) c4754trl_closed c4754trr_closed
theorem c4754t_closed : every (GhostNGram.checkLocal c4754M c4754S 1) c4754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4754tl c4754tr (by decide +kernel) c4754tl_closed c4754tr_closed
noncomputable def c4754 : VerifiedNonhalting4 := ⟨c4754M,
  GhostNGram.check_neverHalts c4754M c4754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4754t_closed)⟩
noncomputable def c4755M : Machine 4 := unpackMachine4 3883495497
noncomputable def c4755tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff0ffc33f3cfc0ff33f03fc3c3000c0c300fc3ff0
noncomputable def c4755tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff40fdc3f4cfdcfc4ff103c70f10fc7ff1
noncomputable def c4755tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c4755tll c4755tlr
noncomputable def c4755trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e3fcbff2c0fbc320fcb0323ff7ffd30cb3f2
noncomputable def c4755trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccfcff8ffe33fbcfe0ffbffe
noncomputable def c4755tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c4755trl c4755trr
noncomputable def c4755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c4755tl c4755tr
noncomputable def c4755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4755t⟩
theorem c4755tll_closed : every (GhostNGram.checkLocal c4755M c4755S 1) c4755tll.values = true := by
  decide +kernel
theorem c4755tlr_closed : every (GhostNGram.checkLocal c4755M c4755S 1) c4755tlr.values = true := by
  decide +kernel
theorem c4755tl_closed : every (GhostNGram.checkLocal c4755M c4755S 1) c4755tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c4755tll c4755tlr (by decide +kernel) c4755tll_closed c4755tlr_closed
theorem c4755trl_closed : every (GhostNGram.checkLocal c4755M c4755S 1) c4755trl.values = true := by
  decide +kernel
theorem c4755trr_closed : every (GhostNGram.checkLocal c4755M c4755S 1) c4755trr.values = true := by
  decide +kernel
theorem c4755tr_closed : every (GhostNGram.checkLocal c4755M c4755S 1) c4755tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c4755trl c4755trr (by decide +kernel) c4755trl_closed c4755trr_closed
theorem c4755t_closed : every (GhostNGram.checkLocal c4755M c4755S 1) c4755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c4755tl c4755tr (by decide +kernel) c4755tl_closed c4755tr_closed
noncomputable def c4755 : VerifiedNonhalting4 := ⟨c4755M,
  GhostNGram.check_neverHalts c4755M c4755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4755t_closed)⟩
noncomputable def c4756M : Machine 4 := unpackMachine4 3893095497
noncomputable def c4756tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f0ff0ffc0cfcf3c03f000c0c3033c33f0
noncomputable def c4756tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f73f13fc7ff103c70f1cff0ffcfff03f1
noncomputable def c4756tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c4756tll c4756tlr
noncomputable def c4756trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fb3f23fcbff2fff70320ff73fd3ff43f2
noncomputable def c4756trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3fffe0ffb3fe3ffbc0f
noncomputable def c4756tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c4756trl c4756trr
noncomputable def c4756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4756tl c4756tr
noncomputable def c4756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4756t⟩
theorem c4756tll_closed : every (GhostNGram.checkLocal c4756M c4756S 1) c4756tll.values = true := by
  decide +kernel
theorem c4756tlr_closed : every (GhostNGram.checkLocal c4756M c4756S 1) c4756tlr.values = true := by
  decide +kernel
theorem c4756tl_closed : every (GhostNGram.checkLocal c4756M c4756S 1) c4756tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c4756tll c4756tlr (by decide +kernel) c4756tll_closed c4756tlr_closed
theorem c4756trl_closed : every (GhostNGram.checkLocal c4756M c4756S 1) c4756trl.values = true := by
  decide +kernel
theorem c4756trr_closed : every (GhostNGram.checkLocal c4756M c4756S 1) c4756trr.values = true := by
  decide +kernel
theorem c4756tr_closed : every (GhostNGram.checkLocal c4756M c4756S 1) c4756tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c4756trl c4756trr (by decide +kernel) c4756trl_closed c4756trr_closed
theorem c4756t_closed : every (GhostNGram.checkLocal c4756M c4756S 1) c4756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4756tl c4756tr (by decide +kernel) c4756tl_closed c4756tr_closed
noncomputable def c4756 : VerifiedNonhalting4 := ⟨c4756M,
  GhostNGram.check_neverHalts c4756M c4756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4756t_closed)⟩
noncomputable def c4757M : Machine 4 := unpackMachine4 3896295497
noncomputable def c4757tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff0cfcf3f03fccfc0ff000c0c300fc3ff0
noncomputable def c4757tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f73f13fc7ff133c7cf1fff00f1c3c43f1
noncomputable def c4757tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c4757tll c4757tlr
noncomputable def c4757trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fb3f23fcbff2fff70320ff73fd3ff43f2
noncomputable def c4757trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3fffe0ffb3fe3ffbc0f
noncomputable def c4757tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c4757trl c4757trr
noncomputable def c4757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4757tl c4757tr
noncomputable def c4757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4757t⟩
theorem c4757tll_closed : every (GhostNGram.checkLocal c4757M c4757S 1) c4757tll.values = true := by
  decide +kernel
theorem c4757tlr_closed : every (GhostNGram.checkLocal c4757M c4757S 1) c4757tlr.values = true := by
  decide +kernel
theorem c4757tl_closed : every (GhostNGram.checkLocal c4757M c4757S 1) c4757tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c4757tll c4757tlr (by decide +kernel) c4757tll_closed c4757tlr_closed
theorem c4757trl_closed : every (GhostNGram.checkLocal c4757M c4757S 1) c4757trl.values = true := by
  decide +kernel
theorem c4757trr_closed : every (GhostNGram.checkLocal c4757M c4757S 1) c4757trr.values = true := by
  decide +kernel
theorem c4757tr_closed : every (GhostNGram.checkLocal c4757M c4757S 1) c4757tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c4757trl c4757trr (by decide +kernel) c4757trl_closed c4757trr_closed
theorem c4757t_closed : every (GhostNGram.checkLocal c4757M c4757S 1) c4757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4757tl c4757tr (by decide +kernel) c4757tl_closed c4757tr_closed
noncomputable def c4757 : VerifiedNonhalting4 := ⟨c4757M,
  GhostNGram.check_neverHalts c4757M c4757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4757t_closed)⟩
noncomputable def c4758M : Machine 4 := unpackMachine4 3845103497
noncomputable def c4758tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff3f0fc00ff303fc0c3f330fc000c30030cc0c0f0fc
noncomputable def c4758tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03f4f3f1fcfc4c0fdf03c433f1003c700f1303c733f1
noncomputable def c4758tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246780) c4758tll c4758tlr
noncomputable def c4758trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f38f3f2fcfc8c00ef0fc833f200fcb03f230fcb33f2
noncomputable def c4758trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33cf00ffc03c30cfcff38ffce33f3bcfce0ff3bffce
noncomputable def c4758tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200654) c4758trl c4758trr
noncomputable def c4758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c4758tl c4758tr
noncomputable def c4758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c4758t⟩
theorem c4758tll_closed : every (GhostNGram.checkLocal c4758M c4758S 2) c4758tll.values = true := by
  decide +kernel
theorem c4758tlr_closed : every (GhostNGram.checkLocal c4758M c4758S 2) c4758tlr.values = true := by
  decide +kernel
theorem c4758tl_closed : every (GhostNGram.checkLocal c4758M c4758S 2) c4758tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246780) c4758tll c4758tlr (by decide +kernel) c4758tll_closed c4758tlr_closed
theorem c4758trl_closed : every (GhostNGram.checkLocal c4758M c4758S 2) c4758trl.values = true := by
  decide +kernel
theorem c4758trr_closed : every (GhostNGram.checkLocal c4758M c4758S 2) c4758trr.values = true := by
  decide +kernel
theorem c4758tr_closed : every (GhostNGram.checkLocal c4758M c4758S 2) c4758tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200654) c4758trl c4758trr (by decide +kernel) c4758trl_closed c4758trr_closed
theorem c4758t_closed : every (GhostNGram.checkLocal c4758M c4758S 2) c4758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c4758tl c4758tr (by decide +kernel) c4758tl_closed c4758tr_closed
noncomputable def c4758 : VerifiedNonhalting4 := ⟨c4758M,
  GhostNGram.check_neverHalts c4758M c4758S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4758t_closed)⟩
noncomputable def c4759M : Machine 4 := unpackMachine4 3851503497
noncomputable def c4759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3203f70fd3fc43f1cfc7ff103c4ffcfff0cfc00c0c30f3f30f1
noncomputable def c4759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff03fccf3f383cecf3bfce033800ec038ff20fcb3f2ffcb0ce
noncomputable def c4759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4759tl c4759tr
noncomputable def c4759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4759t⟩
theorem c4759tl_closed : every (GhostNGram.checkLocal c4759M c4759S 1) c4759tl.values = true := by
  decide +kernel
theorem c4759tr_closed : every (GhostNGram.checkLocal c4759M c4759S 1) c4759tr.values = true := by
  decide +kernel
theorem c4759t_closed : every (GhostNGram.checkLocal c4759M c4759S 1) c4759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4759tl c4759tr (by decide +kernel) c4759tl_closed c4759tr_closed
noncomputable def c4759 : VerifiedNonhalting4 := ⟨c4759M,
  GhostNGram.check_neverHalts c4759M c4759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4759t_closed)⟩
noncomputable def c4760M : Machine 4 := unpackMachine4 3867503497
noncomputable def c4760tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3f033fccc3f3fff00c3f03cfcff3c3ff30fc3c3f030000c330300fcc3f3f0
noncomputable def c4760tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccff4f3fd3f3f4f0fd033f433fd3ffc4f3f103fc400f10fff33ffc00fc7c0fd
noncomputable def c4760tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209916) c4760tll c4760tlr
noncomputable def c4760trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcbcff200fc8f3323fccbc3f2030cbc0323c0cb3ffdf3ff43ffd3fff4fc32
noncomputable def c4760trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3cffcf3c33cf00f3fc3cfccf0ff3bc3cef3f3bc0ce03c3bcf0ef333b3fce
noncomputable def c4760tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c4760trl c4760trr
noncomputable def c4760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c4760tl c4760tr
noncomputable def c4760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 5 3 2 0xfcc3f00), c4760t⟩
theorem c4760tll_closed : every (GhostNGram.checkLocal c4760M c4760S 2) c4760tll.values = true := by
  decide +kernel
theorem c4760tlr_closed : every (GhostNGram.checkLocal c4760M c4760S 2) c4760tlr.values = true := by
  decide +kernel
theorem c4760tl_closed : every (GhostNGram.checkLocal c4760M c4760S 2) c4760tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209916) c4760tll c4760tlr (by decide +kernel) c4760tll_closed c4760tlr_closed
theorem c4760trl_closed : every (GhostNGram.checkLocal c4760M c4760S 2) c4760trl.values = true := by
  decide +kernel
theorem c4760trr_closed : every (GhostNGram.checkLocal c4760M c4760S 2) c4760trr.values = true := by
  decide +kernel
theorem c4760tr_closed : every (GhostNGram.checkLocal c4760M c4760S 2) c4760tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c4760trl c4760trr (by decide +kernel) c4760trl_closed c4760trr_closed
theorem c4760t_closed : every (GhostNGram.checkLocal c4760M c4760S 2) c4760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c4760tl c4760tr (by decide +kernel) c4760tl_closed c4760tr_closed
noncomputable def c4760 : VerifiedNonhalting4 := ⟨c4760M,
  GhostNGram.check_neverHalts c4760M c4760S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4760t_closed)⟩
noncomputable def c4761M : Machine 4 := unpackMachine4 3877103497
noncomputable def c4761tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc400f13cfc4f3fc000c330300c3f3f3fc
noncomputable def c4761tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33ffffe3c03c3ffef00c803f2f00f8fffe
noncomputable def c4761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c4761tl c4761tr
noncomputable def c4761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c4761t⟩
theorem c4761tl_closed : every (GhostNGram.checkLocal c4761M c4761S 2) c4761tl.values = true := by
  decide +kernel
theorem c4761tr_closed : every (GhostNGram.checkLocal c4761M c4761S 2) c4761tr.values = true := by
  decide +kernel
theorem c4761t_closed : every (GhostNGram.checkLocal c4761M c4761S 2) c4761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c4761tl c4761tr (by decide +kernel) c4761tl_closed c4761tr_closed
noncomputable def c4761 : VerifiedNonhalting4 := ⟨c4761M,
  GhostNGram.check_neverHalts c4761M c4761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4761t_closed)⟩
noncomputable def c4762M : Machine 4 := unpackMachine4 3880303497
noncomputable def c4762tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1fff0c3103c7cfc00c0c3033f0ffc
noncomputable def c4762tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70fd33f4c3dcfc4ff1ffc40fd
noncomputable def c4762tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4762tll c4762tlr
noncomputable def c4762trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ecfc8ff2ffcb032cff4ffdfff43f2
noncomputable def c4762trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33cffec3f83fecffbffe
noncomputable def c4762tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c4762trl c4762trr
noncomputable def c4762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4762tl c4762tr
noncomputable def c4762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4762t⟩
theorem c4762tll_closed : every (GhostNGram.checkLocal c4762M c4762S 1) c4762tll.values = true := by
  decide +kernel
theorem c4762tlr_closed : every (GhostNGram.checkLocal c4762M c4762S 1) c4762tlr.values = true := by
  decide +kernel
theorem c4762tl_closed : every (GhostNGram.checkLocal c4762M c4762S 1) c4762tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4762tll c4762tlr (by decide +kernel) c4762tll_closed c4762tlr_closed
theorem c4762trl_closed : every (GhostNGram.checkLocal c4762M c4762S 1) c4762trl.values = true := by
  decide +kernel
theorem c4762trr_closed : every (GhostNGram.checkLocal c4762M c4762S 1) c4762trr.values = true := by
  decide +kernel
theorem c4762tr_closed : every (GhostNGram.checkLocal c4762M c4762S 1) c4762tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c4762trl c4762trr (by decide +kernel) c4762trl_closed c4762trr_closed
theorem c4762t_closed : every (GhostNGram.checkLocal c4762M c4762S 1) c4762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4762tl c4762tr (by decide +kernel) c4762tl_closed c4762tr_closed
noncomputable def c4762 : VerifiedNonhalting4 := ⟨c4762M,
  GhostNGram.check_neverHalts c4762M c4762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4762t_closed)⟩
noncomputable def c4763M : Machine 4 := unpackMachine4 3883503497
noncomputable def c4763tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7ffc03c70f133f3cfc00c0c30f0c0ffc
noncomputable def c4763tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdf3f43fdcff70fd3fc7ff103f4cfd
noncomputable def c4763tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c4763tll c4763tlr
noncomputable def c4763trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbff2c0f8c3e0fcb3f2c0c8c32f0c8ff2
noncomputable def c4763trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffffbc0ff33f3fe33fbcfe0ff8ffe
noncomputable def c4763tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c4763trl c4763trr
noncomputable def c4763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c4763tl c4763tr
noncomputable def c4763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4763t⟩
theorem c4763tll_closed : every (GhostNGram.checkLocal c4763M c4763S 1) c4763tll.values = true := by
  decide +kernel
theorem c4763tlr_closed : every (GhostNGram.checkLocal c4763M c4763S 1) c4763tlr.values = true := by
  decide +kernel
theorem c4763tl_closed : every (GhostNGram.checkLocal c4763M c4763S 1) c4763tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c4763tll c4763tlr (by decide +kernel) c4763tll_closed c4763tlr_closed
theorem c4763trl_closed : every (GhostNGram.checkLocal c4763M c4763S 1) c4763trl.values = true := by
  decide +kernel
theorem c4763trr_closed : every (GhostNGram.checkLocal c4763M c4763S 1) c4763trr.values = true := by
  decide +kernel
theorem c4763tr_closed : every (GhostNGram.checkLocal c4763M c4763S 1) c4763tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c4763trl c4763trr (by decide +kernel) c4763trl_closed c4763trr_closed
theorem c4763t_closed : every (GhostNGram.checkLocal c4763M c4763S 1) c4763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c4763tl c4763tr (by decide +kernel) c4763tl_closed c4763tr_closed
noncomputable def c4763 : VerifiedNonhalting4 := ⟨c4763M,
  GhostNGram.check_neverHalts c4763M c4763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4763t_closed)⟩
noncomputable def c4764M : Machine 4 := unpackMachine4 3886703497
noncomputable def c4764tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00c803f2303f7c0fd300c833f1ccfc430fc000c33030003c4f3f1
noncomputable def c4764tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333cf3cf3f300f3c03c33cff3ff83ffef03f80ffe33ffb3ffe
noncomputable def c4764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c4764tl c4764tr
noncomputable def c4764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c4764t⟩
theorem c4764tl_closed : every (GhostNGram.checkLocal c4764M c4764S 2) c4764tl.values = true := by
  decide +kernel
theorem c4764tr_closed : every (GhostNGram.checkLocal c4764M c4764S 2) c4764tr.values = true := by
  decide +kernel
theorem c4764t_closed : every (GhostNGram.checkLocal c4764M c4764S 2) c4764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c4764tl c4764tr (by decide +kernel) c4764tl_closed c4764tr_closed
noncomputable def c4764 : VerifiedNonhalting4 := ⟨c4764M,
  GhostNGram.check_neverHalts c4764M c4764S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4764t_closed)⟩
noncomputable def c4765M : Machine 4 := unpackMachine4 3893103497
noncomputable def c4765tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f0ff0ffc0cfcf3c03f000c0c3033c33f0
noncomputable def c4765tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f73f13fc7ff103c70f1cff0ffcfff03f1
noncomputable def c4765tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c4765tll c4765tlr
noncomputable def c4765trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fb3f23fcbff2fff70320ff73fd3ff43f2
noncomputable def c4765trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3fffe0ffb3fe3ffbc0f
noncomputable def c4765tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c4765trl c4765trr
noncomputable def c4765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4765tl c4765tr
noncomputable def c4765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4765t⟩
theorem c4765tll_closed : every (GhostNGram.checkLocal c4765M c4765S 1) c4765tll.values = true := by
  decide +kernel
theorem c4765tlr_closed : every (GhostNGram.checkLocal c4765M c4765S 1) c4765tlr.values = true := by
  decide +kernel
theorem c4765tl_closed : every (GhostNGram.checkLocal c4765M c4765S 1) c4765tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c4765tll c4765tlr (by decide +kernel) c4765tll_closed c4765tlr_closed
theorem c4765trl_closed : every (GhostNGram.checkLocal c4765M c4765S 1) c4765trl.values = true := by
  decide +kernel
theorem c4765trr_closed : every (GhostNGram.checkLocal c4765M c4765S 1) c4765trr.values = true := by
  decide +kernel
theorem c4765tr_closed : every (GhostNGram.checkLocal c4765M c4765S 1) c4765tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c4765trl c4765trr (by decide +kernel) c4765trl_closed c4765trr_closed
theorem c4765t_closed : every (GhostNGram.checkLocal c4765M c4765S 1) c4765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4765tl c4765tr (by decide +kernel) c4765tl_closed c4765tr_closed
noncomputable def c4765 : VerifiedNonhalting4 := ⟨c4765M,
  GhostNGram.check_neverHalts c4765M c4765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4765t_closed)⟩
noncomputable def c4766M : Machine 4 := unpackMachine4 3896303497
noncomputable def c4766tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7ffc03c7cfc00c0c3033f0ffc
noncomputable def c4766tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40fdc3f4ff1f3c43f1cfc7ff1
noncomputable def c4766tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c4766tll c4766tlr
noncomputable def c4766tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fc0ff33cffe0ffb3fefffb03e3fcbff20fc8ffdfff7032cfcb0fe
noncomputable def c4766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c4766tl c4766tr
noncomputable def c4766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4766t⟩
theorem c4766tll_closed : every (GhostNGram.checkLocal c4766M c4766S 1) c4766tll.values = true := by
  decide +kernel
theorem c4766tlr_closed : every (GhostNGram.checkLocal c4766M c4766S 1) c4766tlr.values = true := by
  decide +kernel
theorem c4766tl_closed : every (GhostNGram.checkLocal c4766M c4766S 1) c4766tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c4766tll c4766tlr (by decide +kernel) c4766tll_closed c4766tlr_closed
theorem c4766tr_closed : every (GhostNGram.checkLocal c4766M c4766S 1) c4766tr.values = true := by
  decide +kernel
theorem c4766t_closed : every (GhostNGram.checkLocal c4766M c4766S 1) c4766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c4766tl c4766tr (by decide +kernel) c4766tl_closed c4766tr_closed
noncomputable def c4766 : VerifiedNonhalting4 := ⟨c4766M,
  GhostNGram.check_neverHalts c4766M c4766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4766t_closed)⟩
noncomputable def c4767M : Machine 4 := unpackMachine4 3841911497
noncomputable def c4767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcbc0fcfcb0320fc8ff203f40f1c3c4cfc00c0c30f3f30fd
noncomputable def c4767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4767t⟩
theorem c4767t_closed : every (GhostNGram.checkLocal c4767M c4767S 1) c4767t.values = true := by
  decide +kernel
noncomputable def c4767 : VerifiedNonhalting4 := ⟨c4767M,
  GhostNGram.check_neverHalts c4767M c4767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4767t_closed)⟩
noncomputable def c4768M : Machine 4 := unpackMachine4 3905919497
noncomputable def c4768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40f1c3c40fdc3f0cfc00c0c3003f3cfc
noncomputable def c4768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cfc3ff0cc0fffc83c30fcb3f23fcb3c3
noncomputable def c4768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4768tl c4768tr
noncomputable def c4768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4768t⟩
theorem c4768tl_closed : every (GhostNGram.checkLocal c4768M c4768S 1) c4768tl.values = true := by
  decide +kernel
theorem c4768tr_closed : every (GhostNGram.checkLocal c4768M c4768S 1) c4768tr.values = true := by
  decide +kernel
theorem c4768t_closed : every (GhostNGram.checkLocal c4768M c4768S 1) c4768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4768tl c4768tr (by decide +kernel) c4768tl_closed c4768tr_closed
noncomputable def c4768 : VerifiedNonhalting4 := ⟨c4768M,
  GhostNGram.check_neverHalts c4768M c4768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4768t_closed)⟩
noncomputable def c4769M : Machine 4 := unpackMachine4 3969919497
noncomputable def c4769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c40fdc3f7cfc00c0c3033f00f1
noncomputable def c4769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cfc3ff0c3c3cfc8ff2ffcb3c3
noncomputable def c4769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4769tl c4769tr
noncomputable def c4769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4769t⟩
theorem c4769tl_closed : every (GhostNGram.checkLocal c4769M c4769S 1) c4769tl.values = true := by
  decide +kernel
theorem c4769tr_closed : every (GhostNGram.checkLocal c4769M c4769S 1) c4769tr.values = true := by
  decide +kernel
theorem c4769t_closed : every (GhostNGram.checkLocal c4769M c4769S 1) c4769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4769tl c4769tr (by decide +kernel) c4769tl_closed c4769tr_closed
noncomputable def c4769 : VerifiedNonhalting4 := ⟨c4769M,
  GhostNGram.check_neverHalts c4769M c4769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4769t_closed)⟩
noncomputable def c4770M : Machine 4 := unpackMachine4 4225919497
noncomputable def c4770t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c03fc03200fc8f3c30c3f000f1000c330300fcf3c0fd
noncomputable def c4770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c4770t⟩
theorem c4770t_closed : every (GhostNGram.checkLocal c4770M c4770S 2) c4770t.values = true := by
  decide +kernel
noncomputable def c4770 : VerifiedNonhalting4 := ⟨c4770M,
  GhostNGram.check_neverHalts c4770M c4770S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4770t_closed)⟩
noncomputable def c4771M : Machine 4 := unpackMachine4 4417919497
noncomputable def c4771tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f2c0fc8c0fdf03f7c032cc3f000f1000c330300c3f300f1
noncomputable def c4771tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0fcfc3f0f0f33c3fcf0f3cf0cf00ff0fc833c3ccf0c0f0f
noncomputable def c4771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c4771tl c4771tr
noncomputable def c4771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0xfcc3f0cc00), c4771t⟩
theorem c4771tl_closed : every (GhostNGram.checkLocal c4771M c4771S 2) c4771tl.values = true := by
  decide +kernel
theorem c4771tr_closed : every (GhostNGram.checkLocal c4771M c4771S 2) c4771tr.values = true := by
  decide +kernel
theorem c4771t_closed : every (GhostNGram.checkLocal c4771M c4771S 2) c4771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c4771tl c4771tr (by decide +kernel) c4771tl_closed c4771tr_closed
noncomputable def c4771 : VerifiedNonhalting4 := ⟨c4771M,
  GhostNGram.check_neverHalts c4771M c4771S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4771t_closed)⟩
noncomputable def c4772M : Machine 4 := unpackMachine4 4545919497
noncomputable def c4772tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c40fdc3f7cfc00c0c3033f00f1
noncomputable def c4772tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cff3ffcc3f3cfc8ff2ffcb3f3
noncomputable def c4772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4772tl c4772tr
noncomputable def c4772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4772t⟩
theorem c4772tl_closed : every (GhostNGram.checkLocal c4772M c4772S 1) c4772tl.values = true := by
  decide +kernel
theorem c4772tr_closed : every (GhostNGram.checkLocal c4772M c4772S 1) c4772tr.values = true := by
  decide +kernel
theorem c4772t_closed : every (GhostNGram.checkLocal c4772M c4772S 1) c4772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4772tl c4772tr (by decide +kernel) c4772tl_closed c4772tr_closed
noncomputable def c4772 : VerifiedNonhalting4 := ⟨c4772M,
  GhostNGram.check_neverHalts c4772M c4772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4772t_closed)⟩
noncomputable def c4773M : Machine 4 := unpackMachine4 5185767497
noncomputable def c4773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003f03f3f23fcbff203c70f100c0cfcf3f03f2
noncomputable def c4773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4773t⟩
theorem c4773t_closed : every (GhostNGram.checkLocal c4773M c4773S 1) c4773t.values = true := by
  decide +kernel
noncomputable def c4773 : VerifiedNonhalting4 := ⟨c4773M,
  GhostNGram.check_neverHalts c4773M c4773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4773t_closed)⟩
noncomputable def c4774M : Machine 4 := unpackMachine4 5249767497
noncomputable def c4774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cb03103c70f133f3cfc00c0c3cf0f0031
noncomputable def c4774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fffcb003f00f3f233cbcf20fc8ff2
noncomputable def c4774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4774tl c4774tr
noncomputable def c4774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4774t⟩
theorem c4774tl_closed : every (GhostNGram.checkLocal c4774M c4774S 1) c4774tl.values = true := by
  decide +kernel
theorem c4774tr_closed : every (GhostNGram.checkLocal c4774M c4774S 1) c4774tr.values = true := by
  decide +kernel
theorem c4774t_closed : every (GhostNGram.checkLocal c4774M c4774S 1) c4774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4774tl c4774tr (by decide +kernel) c4774tl_closed c4774tr_closed
noncomputable def c4774 : VerifiedNonhalting4 := ⟨c4774M,
  GhostNGram.check_neverHalts c4774M c4774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4774t_closed)⟩
noncomputable def c4775M : Machine 4 := unpackMachine4 5313775497
noncomputable def c4775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c70f10334cfc00c0c3000f3cfc
noncomputable def c4775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f003300cff2c0c83f2cfcbff2
noncomputable def c4775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c4775tl c4775tr
noncomputable def c4775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4775t⟩
theorem c4775tl_closed : every (GhostNGram.checkLocal c4775M c4775S 1) c4775tl.values = true := by
  decide +kernel
theorem c4775tr_closed : every (GhostNGram.checkLocal c4775M c4775S 1) c4775tr.values = true := by
  decide +kernel
theorem c4775t_closed : every (GhostNGram.checkLocal c4775M c4775S 1) c4775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c4775tl c4775tr (by decide +kernel) c4775tl_closed c4775tr_closed
noncomputable def c4775 : VerifiedNonhalting4 := ⟨c4775M,
  GhostNGram.check_neverHalts c4775M c4775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4775t_closed)⟩
noncomputable def c4776M : Machine 4 := unpackMachine4 5313783497
noncomputable def c4776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3340f1c3c400d33f3cfc00c0c3030f0031
noncomputable def c4776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fff2c00fc030fcb3f2c0c80f2c3c8ff2
noncomputable def c4776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c4776tl c4776tr
noncomputable def c4776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4776t⟩
theorem c4776tl_closed : every (GhostNGram.checkLocal c4776M c4776S 1) c4776tl.values = true := by
  decide +kernel
theorem c4776tr_closed : every (GhostNGram.checkLocal c4776M c4776S 1) c4776tr.values = true := by
  decide +kernel
theorem c4776t_closed : every (GhostNGram.checkLocal c4776M c4776S 1) c4776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c4776tl c4776tr (by decide +kernel) c4776tl_closed c4776tr_closed
noncomputable def c4776 : VerifiedNonhalting4 := ⟨c4776M,
  GhostNGram.check_neverHalts c4776M c4776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4776t_closed)⟩
noncomputable def c4777M : Machine 4 := unpackMachine4 5313799497
noncomputable def c4777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3370f10337cfc00c0c3033f00f1
noncomputable def c4777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f003003fff20fcb3f23fc8003
noncomputable def c4777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c4777tl c4777tr
noncomputable def c4777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4777t⟩
theorem c4777tl_closed : every (GhostNGram.checkLocal c4777M c4777S 1) c4777tl.values = true := by
  decide +kernel
theorem c4777tr_closed : every (GhostNGram.checkLocal c4777M c4777S 1) c4777tr.values = true := by
  decide +kernel
theorem c4777t_closed : every (GhostNGram.checkLocal c4777M c4777S 1) c4777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c4777tl c4777tr (by decide +kernel) c4777tl_closed c4777tr_closed
noncomputable def c4777 : VerifiedNonhalting4 := ⟨c4777M,
  GhostNGram.check_neverHalts c4777M c4777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4777t_closed)⟩
noncomputable def c4778M : Machine 4 := unpackMachine4 5313839497
noncomputable def c4778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c80f203370cd00cbcfc03c4c3c00c0c3033f30f1
noncomputable def c4778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03f03c303cc0cf03ffcb0030fcb3f23fcbc03
noncomputable def c4778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c4778tl c4778tr
noncomputable def c4778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4778t⟩
theorem c4778tl_closed : every (GhostNGram.checkLocal c4778M c4778S 1) c4778tl.values = true := by
  decide +kernel
theorem c4778tr_closed : every (GhostNGram.checkLocal c4778M c4778S 1) c4778tr.values = true := by
  decide +kernel
theorem c4778t_closed : every (GhostNGram.checkLocal c4778M c4778S 1) c4778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c4778tl c4778tr (by decide +kernel) c4778tl_closed c4778tr_closed
noncomputable def c4778 : VerifiedNonhalting4 := ⟨c4778M,
  GhostNGram.check_neverHalts c4778M c4778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4778t_closed)⟩
noncomputable def c4779M : Machine 4 := unpackMachine4 5313855497
noncomputable def c4779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f4cfc00c0c3030f3cfc
noncomputable def c4779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f003f00cff2c0c83f2cfcbff2
noncomputable def c4779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c4779tl c4779tr
noncomputable def c4779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4779t⟩
theorem c4779tl_closed : every (GhostNGram.checkLocal c4779M c4779S 1) c4779tl.values = true := by
  decide +kernel
theorem c4779tr_closed : every (GhostNGram.checkLocal c4779M c4779S 1) c4779tr.values = true := by
  decide +kernel
theorem c4779t_closed : every (GhostNGram.checkLocal c4779M c4779S 1) c4779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c4779tl c4779tr (by decide +kernel) c4779tl_closed c4779tr_closed
noncomputable def c4779 : VerifiedNonhalting4 := ⟨c4779M,
  GhostNGram.check_neverHalts c4779M c4779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4779t_closed)⟩
noncomputable def c4780M : Machine 4 := unpackMachine4 5313879497
noncomputable def c4780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f003303cff20fcb3f2ffcb0fdc3c40fdf3f003030c0cfc03c4032
noncomputable def c4780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4780t⟩
theorem c4780t_closed : every (GhostNGram.checkLocal c4780M c4780S 1) c4780t.values = true := by
  decide +kernel
noncomputable def c4780 : VerifiedNonhalting4 := ⟨c4780M,
  GhostNGram.check_neverHalts c4780M c4780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4780t_closed)⟩
noncomputable def c4781M : Machine 4 := unpackMachine4 5313903497
noncomputable def c4781tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x32003f700fdc0fc700f100fc7c3f1fcff033fcccff030fc000c03030cc3f000f1
noncomputable def c4781tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c33ff0cff003f0003f000cf00f3ffcb0ff2f3fcbc3f200fcb03f203fcbfff2
noncomputable def c4781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c4781tl c4781tr
noncomputable def c4781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c4781t⟩
theorem c4781tl_closed : every (GhostNGram.checkLocal c4781M c4781S 2) c4781tl.values = true := by
  decide +kernel
theorem c4781tr_closed : every (GhostNGram.checkLocal c4781M c4781S 2) c4781tr.values = true := by
  decide +kernel
theorem c4781t_closed : every (GhostNGram.checkLocal c4781M c4781S 2) c4781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c4781tl c4781tr (by decide +kernel) c4781tl_closed c4781tr_closed
noncomputable def c4781 : VerifiedNonhalting4 := ⟨c4781M,
  GhostNGram.check_neverHalts c4781M c4781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4781t_closed)⟩
noncomputable def c4782M : Machine 4 := unpackMachine4 5313911497
noncomputable def c4782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fffcb003cfc80320fc8ff203f40f1c3c4cfc00c0c30f3f30fd
noncomputable def c4782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4782t⟩
theorem c4782t_closed : every (GhostNGram.checkLocal c4782M c4782S 1) c4782t.values = true := by
  decide +kernel
noncomputable def c4782 : VerifiedNonhalting4 := ⟨c4782M,
  GhostNGram.check_neverHalts c4782M c4782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4782t_closed)⟩
noncomputable def c4783M : Machine 4 := unpackMachine4 5505775497
noncomputable def c4783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x337cfc03c70f100f303c00c0c30f0c0cfc
noncomputable def c4783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fffcb003300f3f23337ccd0fc8ff2
noncomputable def c4783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4783tl c4783tr
noncomputable def c4783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4783t⟩
theorem c4783tl_closed : every (GhostNGram.checkLocal c4783M c4783S 1) c4783tl.values = true := by
  decide +kernel
theorem c4783tr_closed : every (GhostNGram.checkLocal c4783M c4783S 1) c4783tr.values = true := by
  decide +kernel
theorem c4783t_closed : every (GhostNGram.checkLocal c4783M c4783S 1) c4783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4783tl c4783tr (by decide +kernel) c4783tl_closed c4783tr_closed
noncomputable def c4783 : VerifiedNonhalting4 := ⟨c4783M,
  GhostNGram.check_neverHalts c4783M c4783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4783t_closed)⟩
noncomputable def c4784M : Machine 4 := unpackMachine4 5505783497
noncomputable def c4784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3700d00c40f1c3c7c3c33f3c3000c0c3030f3cfc
noncomputable def c4784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00fc0f3fcbff2c00f0f20fcbccdc334ccd03cb3f2
noncomputable def c4784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4784tl c4784tr
noncomputable def c4784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4784t⟩
theorem c4784tl_closed : every (GhostNGram.checkLocal c4784M c4784S 1) c4784tl.values = true := by
  decide +kernel
theorem c4784tr_closed : every (GhostNGram.checkLocal c4784M c4784S 1) c4784tr.values = true := by
  decide +kernel
theorem c4784t_closed : every (GhostNGram.checkLocal c4784M c4784S 1) c4784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4784tl c4784tr (by decide +kernel) c4784tl_closed c4784tr_closed
noncomputable def c4784 : VerifiedNonhalting4 := ⟨c4784M,
  GhostNGram.check_neverHalts c4784M c4784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4784t_closed)⟩
noncomputable def c4785M : Machine 4 := unpackMachine4 5505815497
noncomputable def c4785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc03c433c3cf3f3c0cc0f3000c0c30f0c3f30
noncomputable def c4785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3ccc3f30fc0fc00f3033337ccd0fcb0c3
noncomputable def c4785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4785tl c4785tr
noncomputable def c4785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4785t⟩
theorem c4785tl_closed : every (GhostNGram.checkLocal c4785M c4785S 1) c4785tl.values = true := by
  decide +kernel
theorem c4785tr_closed : every (GhostNGram.checkLocal c4785M c4785S 1) c4785tr.values = true := by
  decide +kernel
theorem c4785t_closed : every (GhostNGram.checkLocal c4785M c4785S 1) c4785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4785tl c4785tr (by decide +kernel) c4785tl_closed c4785tr_closed
noncomputable def c4785 : VerifiedNonhalting4 := ⟨c4785M,
  GhostNGram.check_neverHalts c4785M c4785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4785t_closed)⟩
noncomputable def c4786M : Machine 4 := unpackMachine4 5505823497
noncomputable def c4786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03400d303433133f003103c4f3c30f3c3c3cc003030c3c30fcc3f3c
noncomputable def c4786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0ff30fc0ffc0fc03cc0f0c30fcbccd03c80cd3c37f0d3337003
noncomputable def c4786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c4786tl c4786tr
noncomputable def c4786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4786t⟩
theorem c4786tl_closed : every (GhostNGram.checkLocal c4786M c4786S 1) c4786tl.values = true := by
  decide +kernel
theorem c4786tr_closed : every (GhostNGram.checkLocal c4786M c4786S 1) c4786tr.values = true := by
  decide +kernel
theorem c4786t_closed : every (GhostNGram.checkLocal c4786M c4786S 1) c4786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c4786tl c4786tr (by decide +kernel) c4786tl_closed c4786tr_closed
noncomputable def c4786 : VerifiedNonhalting4 := ⟨c4786M,
  GhostNGram.check_neverHalts c4786M c4786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4786t_closed)⟩
noncomputable def c4787M : Machine 4 := unpackMachine4 5505839497
noncomputable def c4787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334cfc03c40cd0cc0f3000c0c30f0c3f30
noncomputable def c4787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0fcc0c0c30fcb0030c0f0c3
noncomputable def c4787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4787tl c4787tr
noncomputable def c4787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c4787t⟩
theorem c4787tl_closed : every (GhostNGram.checkLocal c4787M c4787S 1) c4787tl.values = true := by
  decide +kernel
theorem c4787tr_closed : every (GhostNGram.checkLocal c4787M c4787S 1) c4787tr.values = true := by
  decide +kernel
theorem c4787t_closed : every (GhostNGram.checkLocal c4787M c4787S 1) c4787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4787tl c4787tr (by decide +kernel) c4787tl_closed c4787tr_closed
noncomputable def c4787 : VerifiedNonhalting4 := ⟨c4787M,
  GhostNGram.check_neverHalts c4787M c4787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4787t_closed)⟩
noncomputable def c4788M : Machine 4 := unpackMachine4 5505855497
noncomputable def c4788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00fc0f0fc8cfdf3f700303c7c3c33f3c3000c0c3030f00fd
noncomputable def c4788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4788t⟩
theorem c4788t_closed : every (GhostNGram.checkLocal c4788M c4788S 1) c4788t.values = true := by
  decide +kernel
noncomputable def c4788 : VerifiedNonhalting4 := ⟨c4788M,
  GhostNGram.check_neverHalts c4788M c4788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4788t_closed)⟩
noncomputable def c4789M : Machine 4 := unpackMachine4 5505879497
noncomputable def c4789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff3f43f2c00c0f103f7c3000c0c3033f0cfd
noncomputable def c4789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4789t⟩
theorem c4789t_closed : every (GhostNGram.checkLocal c4789M c4789S 1) c4789t.values = true := by
  decide +kernel
noncomputable def c4789 : VerifiedNonhalting4 := ⟨c4789M,
  GhostNGram.check_neverHalts c4789M c4789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4789t_closed)⟩
noncomputable def c4790M : Machine 4 := unpackMachine4 5505903497
noncomputable def c4790tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0xb1e026a5a258409a968b1e018a5a258406296859e026a5a1678042968b1e010a5a001d53cd140000000c0001c00cd141cd0084ca1678062968
noncomputable def c4790tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x8659a985d000000c50186562985d0d966a61747a59a985d21950a617436562985d0d950a61747a5ae385d2196b8e1747a542985d1e958a6174
noncomputable def c4790tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 58363273588) c4790tlll c4790tllr
noncomputable def c4790tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x35662975e5eb18a5d7935642975e5eb10a5d7986c42975e4d5ab8dd797acae375e401c84d5350004d53c74002354f1d007ae354d61b2b8dd79
noncomputable def c4790tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x7a59a9ae161966a6b857a5629ae161958a6b853659a9ae15e96b8eb85865ae3ae161b26a5d793569a975e5eb26a5d79365ae3ae14d958a6b85
noncomputable def c4790tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 144712555897) c4790tlrl c4790tlrr
noncomputable def c4790tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 22267137) c4790tll c4790tlr
noncomputable def c4790trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x1cda5d956967a3765b20000c51c08000f147021cd8dd956967a9ae395b1ea6b8e565863ae39559e8eb8e56c7a3ae3951cda6b8e565869ae395
noncomputable def c4790trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x85a000610d678021a4f1cd4d558fc73635563f79a000610cd280008031cd000283ec7a9765b29618dd96c967a9765b2961a5d96c9e68001023
noncomputable def c4790trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 191029011890) c4790trll c4790trlr
noncomputable def c4790trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x85a0009a6ec78041aa7b1ea6bb23e5869aec8f79a0009a6ec7a3aec8f9618ebb23e168002663356ae3795de6800266359e8ebb23d67a9aec8f
noncomputable def c4790trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x7ac9a97abe1b26a5eaf86c4297abdeb18a5eaf86c6297abdeb2b8deaf86cae37abec78099aa7b1e0186a9e584061aa79610266a9deb10a5eaf
noncomputable def c4790trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 161128651431) c4790trrl c4790trrr
noncomputable def c4790tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 57319677527) c4790trl c4790trr
noncomputable def c4790t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 30974600085) c4790tl c4790tr
noncomputable def c4790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 2 6 0xa6b8eb9a9629429026ae30188d54d521301054f008003000), (unpackWindows 12 2 6 0x86c7ac8657a5365961b1e59e3561cd007000), c4790t⟩
theorem c4790tlll_closed : every (GhostNGram.checkLocal c4790M c4790S 1) c4790tlll.values = true := by
  decide +kernel
theorem c4790tllr_closed : every (GhostNGram.checkLocal c4790M c4790S 1) c4790tllr.values = true := by
  decide +kernel
theorem c4790tll_closed : every (GhostNGram.checkLocal c4790M c4790S 1) c4790tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 58363273588) c4790tlll c4790tllr (by decide +kernel) c4790tlll_closed c4790tllr_closed
theorem c4790tlrl_closed : every (GhostNGram.checkLocal c4790M c4790S 1) c4790tlrl.values = true := by
  decide +kernel
theorem c4790tlrr_closed : every (GhostNGram.checkLocal c4790M c4790S 1) c4790tlrr.values = true := by
  decide +kernel
theorem c4790tlr_closed : every (GhostNGram.checkLocal c4790M c4790S 1) c4790tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 144712555897) c4790tlrl c4790tlrr (by decide +kernel) c4790tlrl_closed c4790tlrr_closed
theorem c4790tl_closed : every (GhostNGram.checkLocal c4790M c4790S 1) c4790tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 22267137) c4790tll c4790tlr (by decide +kernel) c4790tll_closed c4790tlr_closed
theorem c4790trll_closed : every (GhostNGram.checkLocal c4790M c4790S 1) c4790trll.values = true := by
  decide +kernel
theorem c4790trlr_closed : every (GhostNGram.checkLocal c4790M c4790S 1) c4790trlr.values = true := by
  decide +kernel
theorem c4790trl_closed : every (GhostNGram.checkLocal c4790M c4790S 1) c4790trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 191029011890) c4790trll c4790trlr (by decide +kernel) c4790trll_closed c4790trlr_closed
theorem c4790trrl_closed : every (GhostNGram.checkLocal c4790M c4790S 1) c4790trrl.values = true := by
  decide +kernel
theorem c4790trrr_closed : every (GhostNGram.checkLocal c4790M c4790S 1) c4790trrr.values = true := by
  decide +kernel
theorem c4790trr_closed : every (GhostNGram.checkLocal c4790M c4790S 1) c4790trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 161128651431) c4790trrl c4790trrr (by decide +kernel) c4790trrl_closed c4790trrr_closed
theorem c4790tr_closed : every (GhostNGram.checkLocal c4790M c4790S 1) c4790tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 57319677527) c4790trl c4790trr (by decide +kernel) c4790trl_closed c4790trr_closed
theorem c4790t_closed : every (GhostNGram.checkLocal c4790M c4790S 1) c4790t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 30974600085) c4790tl c4790tr (by decide +kernel) c4790tl_closed c4790tr_closed
noncomputable def c4790 : VerifiedNonhalting4 := ⟨c4790M,
  GhostNGram.check_neverHalts c4790M c4790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4790t_closed)⟩
noncomputable def c4791M : Machine 4 := unpackMachine4 5505919497
noncomputable def c4791t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c03cff000c000f3c03c30fd00fc830fc000c0f030003c40003
noncomputable def c4791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c4791t⟩
theorem c4791t_closed : every (GhostNGram.checkLocal c4791M c4791S 2) c4791t.values = true := by
  decide +kernel
noncomputable def c4791 : VerifiedNonhalting4 := ⟨c4791M,
  GhostNGram.check_neverHalts c4791M c4791S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4791t_closed)⟩
noncomputable def c4792M : Machine 4 := unpackMachine4 5614567497
noncomputable def c4792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f33fbcfec00c0f10fc8c3100c0cfcf0c40fe
noncomputable def c4792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4792t⟩
theorem c4792t_closed : every (GhostNGram.checkLocal c4792M c4792S 1) c4792t.values = true := by
  decide +kernel
noncomputable def c4792 : VerifiedNonhalting4 := ⟨c4792M,
  GhostNGram.check_neverHalts c4792M c4792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4792t_closed)⟩
noncomputable def c4793M : Machine 4 := unpackMachine4 5633799497
noncomputable def c4793tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33403203370cd3337cfc03c7c3000c0c3033f30f1
noncomputable def c4793tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300ff03c003c00c00fcfc8ff230cbc320fcbff2
noncomputable def c4793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c4793tl c4793tr
noncomputable def c4793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4793t⟩
theorem c4793tl_closed : every (GhostNGram.checkLocal c4793M c4793S 1) c4793tl.values = true := by
  decide +kernel
theorem c4793tr_closed : every (GhostNGram.checkLocal c4793M c4793S 1) c4793tr.values = true := by
  decide +kernel
theorem c4793t_closed : every (GhostNGram.checkLocal c4793M c4793S 1) c4793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c4793tl c4793tr (by decide +kernel) c4793tl_closed c4793tr_closed
noncomputable def c4793 : VerifiedNonhalting4 := ⟨c4793M,
  GhostNGram.check_neverHalts c4793M c4793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4793t_closed)⟩
noncomputable def c4794M : Machine 4 := unpackMachine4 5633839497
noncomputable def c4794tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc03ff0ff3c033f03cfc0f0f0fc3c03330000c3f0300fcc0fcf0
noncomputable def c4794tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff34f0323cf340fcd0ff34f0cd033343cfcfffc030fc003c433cd
noncomputable def c4794tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c4794tll c4794tlr
noncomputable def c4794trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf030cccc300c0c0f033030cff3200fc80f320ccc8f3320fccbc003
noncomputable def c4794trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3cff0f0cc3cf30f03c3ccfc3f3f0fc3c300f0cc3c303f0cf00f
noncomputable def c4794tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249027) c4794trl c4794trr
noncomputable def c4794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c4794tl c4794tr
noncomputable def c4794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c4794t⟩
theorem c4794tll_closed : every (GhostNGram.checkLocal c4794M c4794S 2) c4794tll.values = true := by
  decide +kernel
theorem c4794tlr_closed : every (GhostNGram.checkLocal c4794M c4794S 2) c4794tlr.values = true := by
  decide +kernel
theorem c4794tl_closed : every (GhostNGram.checkLocal c4794M c4794S 2) c4794tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c4794tll c4794tlr (by decide +kernel) c4794tll_closed c4794tlr_closed
theorem c4794trl_closed : every (GhostNGram.checkLocal c4794M c4794S 2) c4794trl.values = true := by
  decide +kernel
theorem c4794trr_closed : every (GhostNGram.checkLocal c4794M c4794S 2) c4794trr.values = true := by
  decide +kernel
theorem c4794tr_closed : every (GhostNGram.checkLocal c4794M c4794S 2) c4794tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249027) c4794trl c4794trr (by decide +kernel) c4794trl_closed c4794trr_closed
theorem c4794t_closed : every (GhostNGram.checkLocal c4794M c4794S 2) c4794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c4794tl c4794tr (by decide +kernel) c4794tl_closed c4794tr_closed
noncomputable def c4794 : VerifiedNonhalting4 := ⟨c4794M,
  GhostNGram.check_neverHalts c4794M c4794S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4794t_closed)⟩
noncomputable def c4795M : Machine 4 := unpackMachine4 5633879497
noncomputable def c4795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003f03cc32f0c83f203c4cfd00c3c3033f3cfd
noncomputable def c4795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4795t⟩
theorem c4795t_closed : every (GhostNGram.checkLocal c4795M c4795S 1) c4795t.values = true := by
  decide +kernel
noncomputable def c4795 : VerifiedNonhalting4 := ⟨c4795M,
  GhostNGram.check_neverHalts c4795M c4795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4795t_closed)⟩
noncomputable def c4796M : Machine 4 := unpackMachine4 5633919497
noncomputable def c4796tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1f33bcefa150ccef3be8a4320bcefa007c82f3be854320bcefa000ccef3be8000f3bcee8190c8000ba0000e0bcee80efc8000ba000000000600003800379454320002e8000c82f3be8
noncomputable def c4796tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x82a000232a8ec80008caa000179a0e081485e779e500000194e080778008caa000f79de794ec800179e5000179de79407780179e50000000ca040005e7799d82a0005e7960a85e779e5
noncomputable def c4796tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2820936776680) c4796tll c4796tlr
noncomputable def c4796trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1d80bcf50d5054ef3d4354140bcf50c0004ef3a1f000e0bcd8fe90502f3d4300013bcd00d50500004036414000100c0005e7acd2052179eb2a8003de7acb23bd4000100c077800050f
noncomputable def c4796trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20a84ef355f05213bcd57e0a802f355f82a0000157cec8000055f05200bcd57d5055e7784fa41579de13e905001784f00293bcf50d505001784f01d8005e13c00a5e7784f
noncomputable def c4796tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2818923511107) c4796trl c4796trr
noncomputable def c4796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2244219481258) c4796tl c4796tr
noncomputable def c4796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2f3b80179de60bcc0018000), (unpackWindows 10 3 5 0xa02903b21054007780eca414a8280038000), c4796t⟩
theorem c4796tll_closed : every (GhostNGram.checkLocal c4796M c4796S 2) c4796tll.values = true := by
  decide +kernel
theorem c4796tlr_closed : every (GhostNGram.checkLocal c4796M c4796S 2) c4796tlr.values = true := by
  decide +kernel
theorem c4796tl_closed : every (GhostNGram.checkLocal c4796M c4796S 2) c4796tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2820936776680) c4796tll c4796tlr (by decide +kernel) c4796tll_closed c4796tlr_closed
theorem c4796trl_closed : every (GhostNGram.checkLocal c4796M c4796S 2) c4796trl.values = true := by
  decide +kernel
theorem c4796trr_closed : every (GhostNGram.checkLocal c4796M c4796S 2) c4796trr.values = true := by
  decide +kernel
theorem c4796tr_closed : every (GhostNGram.checkLocal c4796M c4796S 2) c4796tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2818923511107) c4796trl c4796trr (by decide +kernel) c4796trl_closed c4796trr_closed
theorem c4796t_closed : every (GhostNGram.checkLocal c4796M c4796S 2) c4796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2244219481258) c4796tl c4796tr (by decide +kernel) c4796tl_closed c4796tr_closed
noncomputable def c4796 : VerifiedNonhalting4 := ⟨c4796M,
  GhostNGram.check_neverHalts c4796M c4796S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4796t_closed)⟩
noncomputable def c4797M : Machine 4 := unpackMachine4 5825815497
noncomputable def c4797tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cf0f03cfc0f0033c3ccc3f330000c33030fc0c3303c
noncomputable def c4797tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cd003c7c0cd3c33430fccccf0f33cfccf03cfc
noncomputable def c4797tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c4797tll c4797tlr
noncomputable def c4797trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f33c0cff033f03cc03f2cf334fccdff337c033
noncomputable def c4797trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30f3f3cffcf33c03c3cf33c3cff0f3f33cf3cf3
noncomputable def c4797tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c4797trl c4797trr
noncomputable def c4797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c4797tl c4797tr
noncomputable def c4797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c4797t⟩
theorem c4797tll_closed : every (GhostNGram.checkLocal c4797M c4797S 2) c4797tll.values = true := by
  decide +kernel
theorem c4797tlr_closed : every (GhostNGram.checkLocal c4797M c4797S 2) c4797tlr.values = true := by
  decide +kernel
theorem c4797tl_closed : every (GhostNGram.checkLocal c4797M c4797S 2) c4797tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c4797tll c4797tlr (by decide +kernel) c4797tll_closed c4797tlr_closed
theorem c4797trl_closed : every (GhostNGram.checkLocal c4797M c4797S 2) c4797trl.values = true := by
  decide +kernel
theorem c4797trr_closed : every (GhostNGram.checkLocal c4797M c4797S 2) c4797trr.values = true := by
  decide +kernel
theorem c4797tr_closed : every (GhostNGram.checkLocal c4797M c4797S 2) c4797tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c4797trl c4797trr (by decide +kernel) c4797trl_closed c4797trr_closed
theorem c4797t_closed : every (GhostNGram.checkLocal c4797M c4797S 2) c4797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c4797tl c4797tr (by decide +kernel) c4797tl_closed c4797tr_closed
noncomputable def c4797 : VerifiedNonhalting4 := ⟨c4797M,
  GhostNGram.check_neverHalts c4797M c4797S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4797t_closed)⟩
noncomputable def c4798M : Machine 4 := unpackMachine4 5825895497
noncomputable def c4798tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x7edfb00eb77e4000ef00075ba8dbd5000075ba89c15000075ba8000070000379400000000001803bd49000001805414900000180000001d6ed99c
noncomputable def c4798tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x86dea00eb7cc10000700eb76bd7edea00eb7cc17aa0a00003aa504e1b00eb77e4000000000328101dea00003aa582a0a00003aa5
noncomputable def c4798tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2372724633335780) c4798tll c4798tlr
noncomputable def c4798trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xef0000050f7aa0a0000048382a0a00000483002701d6f9daa0000000065382dbf6f1d6f9daa9c36f1d6f9daa01dea00000483
noncomputable def c4798trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x2700007555fdbf6f0007555f9c36f0007555f86dea000038579c1500000050f0001300eb78377edea0000385704e0a00003857
noncomputable def c4798tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3867325992273167) c4798trl c4798trr
noncomputable def c4798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 85804872072385) c4798tl c4798tr
noncomputable def c4798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 4 5 0xeb7000750000300000), (unpackWindows 18 4 5 0x4e1b86dfb7edfb00013002709c150dbd509c36fdbf6f000ef04e0a82a0a7aa0a86dea7edea01dea0000700000), c4798t⟩
theorem c4798tll_closed : every (GhostNGram.checkLocal c4798M c4798S 3) c4798tll.values = true := by
  decide +kernel
theorem c4798tlr_closed : every (GhostNGram.checkLocal c4798M c4798S 3) c4798tlr.values = true := by
  decide +kernel
theorem c4798tl_closed : every (GhostNGram.checkLocal c4798M c4798S 3) c4798tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2372724633335780) c4798tll c4798tlr (by decide +kernel) c4798tll_closed c4798tlr_closed
theorem c4798trl_closed : every (GhostNGram.checkLocal c4798M c4798S 3) c4798trl.values = true := by
  decide +kernel
theorem c4798trr_closed : every (GhostNGram.checkLocal c4798M c4798S 3) c4798trr.values = true := by
  decide +kernel
theorem c4798tr_closed : every (GhostNGram.checkLocal c4798M c4798S 3) c4798tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3867325992273167) c4798trl c4798trr (by decide +kernel) c4798trl_closed c4798trr_closed
theorem c4798t_closed : every (GhostNGram.checkLocal c4798M c4798S 3) c4798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 85804872072385) c4798tl c4798tr (by decide +kernel) c4798tl_closed c4798tr_closed
noncomputable def c4798 : VerifiedNonhalting4 := ⟨c4798M,
  GhostNGram.check_neverHalts c4798M c4798S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4798t_closed)⟩
noncomputable def c4799M : Machine 4 := unpackMachine4 5825911497
noncomputable def c4799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cfc0f3fc83f2cfcbff203f40f1c3c4cfc00c0c30f3f30fd
noncomputable def c4799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4799t⟩
theorem c4799t_closed : every (GhostNGram.checkLocal c4799M c4799S 1) c4799t.values = true := by
  decide +kernel
noncomputable def c4799 : VerifiedNonhalting4 := ⟨c4799M,
  GhostNGram.check_neverHalts c4799M c4799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4799t_closed)⟩
noncomputable def c4800M : Machine 4 := unpackMachine4 5892967497
noncomputable def c4800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbc3103c70f133f3cfc00c003cc0f0c31
noncomputable def c4800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff33b03330cf0ce3fcbff20338cce
noncomputable def c4800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4800tl c4800tr
noncomputable def c4800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4800t⟩
theorem c4800tl_closed : every (GhostNGram.checkLocal c4800M c4800S 1) c4800tl.values = true := by
  decide +kernel
theorem c4800tr_closed : every (GhostNGram.checkLocal c4800M c4800S 1) c4800tr.values = true := by
  decide +kernel
theorem c4800t_closed : every (GhostNGram.checkLocal c4800M c4800S 1) c4800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4800tl c4800tr (by decide +kernel) c4800tl_closed c4800tr_closed
noncomputable def c4800 : VerifiedNonhalting4 := ⟨c4800M,
  GhostNGram.check_neverHalts c4800M c4800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4800t_closed)⟩
noncomputable def c4801M : Machine 4 := unpackMachine4 5902567497
noncomputable def c4801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f033003f0ceffc80ce00cf3f2c3c43f230c403033f3cfc03c4ff2
noncomputable def c4801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4801t⟩
theorem c4801t_closed : every (GhostNGram.checkLocal c4801M c4801S 1) c4801t.values = true := by
  decide +kernel
noncomputable def c4801 : VerifiedNonhalting4 := ⟨c4801M,
  GhostNGram.check_neverHalts c4801M c4801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4801t_closed)⟩
noncomputable def c4802M : Machine 4 := unpackMachine4 5924967497
noncomputable def c4802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbc3103c70f133f3cfc00c0c3cf0f0c31
noncomputable def c4802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3fb033f0cf0fe3fcbff203f8cfe
noncomputable def c4802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4802tl c4802tr
noncomputable def c4802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4802t⟩
theorem c4802tl_closed : every (GhostNGram.checkLocal c4802M c4802S 1) c4802tl.values = true := by
  decide +kernel
theorem c4802tr_closed : every (GhostNGram.checkLocal c4802M c4802S 1) c4802tr.values = true := by
  decide +kernel
theorem c4802t_closed : every (GhostNGram.checkLocal c4802M c4802S 1) c4802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4802tl c4802tr (by decide +kernel) c4802tl_closed c4802tr_closed
noncomputable def c4802 : VerifiedNonhalting4 := ⟨c4802M,
  GhostNGram.check_neverHalts c4802M c4802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4802t_closed)⟩
noncomputable def c4803M : Machine 4 := unpackMachine4 5934567497
noncomputable def c4803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fc0ccc0f03f8ff2ffcb0fe0fc80f1c3c7cfc00c0cfc30c73f2
noncomputable def c4803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4803t⟩
theorem c4803t_closed : every (GhostNGram.checkLocal c4803M c4803S 1) c4803t.values = true := by
  decide +kernel
noncomputable def c4803 : VerifiedNonhalting4 := ⟨c4803M,
  GhostNGram.check_neverHalts c4803M c4803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4803t_closed)⟩
noncomputable def c4804M : Machine 4 := unpackMachine4 5947367497
noncomputable def c4804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cfc0f03f8ff2ffcb0fe0fc80f1c3c7cfc00c0cfc30c73f2
noncomputable def c4804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4804t⟩
theorem c4804t_closed : every (GhostNGram.checkLocal c4804M c4804S 1) c4804t.values = true := by
  decide +kernel
noncomputable def c4804 : VerifiedNonhalting4 := ⟨c4804M,
  GhostNGram.check_neverHalts c4804M c4804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4804t_closed)⟩
noncomputable def c4805M : Machine 4 := unpackMachine4 5953775497
noncomputable def c4805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13334cfc00c3c30c0f3cfc
noncomputable def c4805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f03330ccff2f0c83f2cfcbff2
noncomputable def c4805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c4805tl c4805tr
noncomputable def c4805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4805t⟩
theorem c4805tl_closed : every (GhostNGram.checkLocal c4805M c4805S 1) c4805tl.values = true := by
  decide +kernel
theorem c4805tr_closed : every (GhostNGram.checkLocal c4805M c4805S 1) c4805tr.values = true := by
  decide +kernel
theorem c4805t_closed : every (GhostNGram.checkLocal c4805M c4805S 1) c4805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c4805tl c4805tr (by decide +kernel) c4805tl_closed c4805tr_closed
noncomputable def c4805 : VerifiedNonhalting4 := ⟨c4805M,
  GhostNGram.check_neverHalts c4805M c4805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4805t_closed)⟩
noncomputable def c4806M : Machine 4 := unpackMachine4 5953783497
noncomputable def c4806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3340f1c3c700d33f3cfc00c3c3030f0031
noncomputable def c4806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fff2c0cfc330fcb3f2f0c80f2c3c8ff2
noncomputable def c4806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c4806tl c4806tr
noncomputable def c4806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4806t⟩
theorem c4806tl_closed : every (GhostNGram.checkLocal c4806M c4806S 1) c4806tl.values = true := by
  decide +kernel
theorem c4806tr_closed : every (GhostNGram.checkLocal c4806M c4806S 1) c4806tr.values = true := by
  decide +kernel
theorem c4806t_closed : every (GhostNGram.checkLocal c4806M c4806S 1) c4806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c4806tl c4806tr (by decide +kernel) c4806tl_closed c4806tr_closed
noncomputable def c4806 : VerifiedNonhalting4 := ⟨c4806M,
  GhostNGram.check_neverHalts c4806M c4806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4806t_closed)⟩
noncomputable def c4807M : Machine 4 := unpackMachine4 5953799497
noncomputable def c4807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f13337cfc00c3c3033f00f1
noncomputable def c4807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f033c03fff20fcb3f23fc8033
noncomputable def c4807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c4807tl c4807tr
noncomputable def c4807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4807t⟩
theorem c4807tl_closed : every (GhostNGram.checkLocal c4807M c4807S 1) c4807tl.values = true := by
  decide +kernel
theorem c4807tr_closed : every (GhostNGram.checkLocal c4807M c4807S 1) c4807tr.values = true := by
  decide +kernel
theorem c4807t_closed : every (GhostNGram.checkLocal c4807M c4807S 1) c4807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c4807tl c4807tr (by decide +kernel) c4807tl_closed c4807tr_closed
noncomputable def c4807 : VerifiedNonhalting4 := ⟨c4807M,
  GhostNGram.check_neverHalts c4807M c4807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4807t_closed)⟩
noncomputable def c4808M : Machine 4 := unpackMachine4 5953855497
noncomputable def c4808tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4cfc00c3c30f0f3cfc
noncomputable def c4808tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f033f0ccff2f0c83f2cfcbff2
noncomputable def c4808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c4808tl c4808tr
noncomputable def c4808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4808t⟩
theorem c4808tl_closed : every (GhostNGram.checkLocal c4808M c4808S 1) c4808tl.values = true := by
  decide +kernel
theorem c4808tr_closed : every (GhostNGram.checkLocal c4808M c4808S 1) c4808tr.values = true := by
  decide +kernel
theorem c4808t_closed : every (GhostNGram.checkLocal c4808M c4808S 1) c4808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c4808tl c4808tr (by decide +kernel) c4808tl_closed c4808tr_closed
noncomputable def c4808 : VerifiedNonhalting4 := ⟨c4808M,
  GhostNGram.check_neverHalts c4808M c4808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4808t_closed)⟩
noncomputable def c4809M : Machine 4 := unpackMachine4 5953879497
noncomputable def c4809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fffcb033cfc8c320fc8ff233f40f1c3c4cfc00c3c30f3f3cfd
noncomputable def c4809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4809t⟩
theorem c4809t_closed : every (GhostNGram.checkLocal c4809M c4809S 1) c4809t.values = true := by
  decide +kernel
noncomputable def c4809 : VerifiedNonhalting4 := ⟨c4809M,
  GhostNGram.check_neverHalts c4809M c4809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4809t_closed)⟩
noncomputable def c4810M : Machine 4 := unpackMachine4 5953895497
noncomputable def c4810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133f4ffcfff00f1f3f03fc00c3c3033f33fc
noncomputable def c4810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f033c03fc0f3fcbff230c83f2cfc8033
noncomputable def c4810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4810tl c4810tr
noncomputable def c4810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4810t⟩
theorem c4810tl_closed : every (GhostNGram.checkLocal c4810M c4810S 1) c4810tl.values = true := by
  decide +kernel
theorem c4810tr_closed : every (GhostNGram.checkLocal c4810M c4810S 1) c4810tr.values = true := by
  decide +kernel
theorem c4810t_closed : every (GhostNGram.checkLocal c4810M c4810S 1) c4810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4810tl c4810tr (by decide +kernel) c4810tl_closed c4810tr_closed
noncomputable def c4810 : VerifiedNonhalting4 := ⟨c4810M,
  GhostNGram.check_neverHalts c4810M c4810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4810t_closed)⟩
noncomputable def c4811M : Machine 4 := unpackMachine4 5953919497
noncomputable def c4811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc8cfdf3f4c32f3f00f100c3c3033f30f1
noncomputable def c4811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cf003fc0fffc8033c0cc0cf
noncomputable def c4811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4811tl c4811tr
noncomputable def c4811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4811t⟩
theorem c4811tl_closed : every (GhostNGram.checkLocal c4811M c4811S 1) c4811tl.values = true := by
  decide +kernel
theorem c4811tr_closed : every (GhostNGram.checkLocal c4811M c4811S 1) c4811tr.values = true := by
  decide +kernel
theorem c4811t_closed : every (GhostNGram.checkLocal c4811M c4811S 1) c4811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4811tl c4811tr (by decide +kernel) c4811tl_closed c4811tr_closed
noncomputable def c4811 : VerifiedNonhalting4 := ⟨c4811M,
  GhostNGram.check_neverHalts c4811M c4811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4811t_closed)⟩
noncomputable def c4812M : Machine 4 := unpackMachine4 6145775497
noncomputable def c4812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf37cfc03c70f103f30fc00c0cf0f3c0cfc
noncomputable def c4812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fffcb033303f3f23f37fcd0fc8ff2
noncomputable def c4812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c4812tl c4812tr
noncomputable def c4812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4812t⟩
theorem c4812tl_closed : every (GhostNGram.checkLocal c4812M c4812S 1) c4812tl.values = true := by
  decide +kernel
theorem c4812tr_closed : every (GhostNGram.checkLocal c4812M c4812S 1) c4812tr.values = true := by
  decide +kernel
theorem c4812t_closed : every (GhostNGram.checkLocal c4812M c4812S 1) c4812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c4812tl c4812tr (by decide +kernel) c4812tl_closed c4812tr_closed
noncomputable def c4812 : VerifiedNonhalting4 := ⟨c4812M,
  GhostNGram.check_neverHalts c4812M c4812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4812t_closed)⟩
noncomputable def c4813M : Machine 4 := unpackMachine4 6145783497
noncomputable def c4813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3370cd03c70f10034cfcf3f3cf000c0cf030f0031
noncomputable def c4813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0f3fcbff2c0cf0f20fcbfcdcf34fcd03cb3f2
noncomputable def c4813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c4813tl c4813tr
noncomputable def c4813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4813t⟩
theorem c4813tl_closed : every (GhostNGram.checkLocal c4813M c4813S 1) c4813tl.values = true := by
  decide +kernel
theorem c4813tr_closed : every (GhostNGram.checkLocal c4813M c4813S 1) c4813tr.values = true := by
  decide +kernel
theorem c4813t_closed : every (GhostNGram.checkLocal c4813M c4813S 1) c4813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c4813tl c4813tr (by decide +kernel) c4813tl_closed c4813tr_closed
noncomputable def c4813 : VerifiedNonhalting4 := ⟨c4813M,
  GhostNGram.check_neverHalts c4813M c4813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4813t_closed)⟩
noncomputable def c4814M : Machine 4 := unpackMachine4 6145823497
noncomputable def c4814tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cd0ff3400f10f3f00c3103c34303c0f0f0fcf0000c0f0f03ffc030fc
noncomputable def c4814tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f03cff0ff0fcfcff33c03cfc33f3cccf03300fcbc033f30ccff33
noncomputable def c4814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c4814tl c4814tr
noncomputable def c4814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c4814t⟩
theorem c4814tl_closed : every (GhostNGram.checkLocal c4814M c4814S 2) c4814tl.values = true := by
  decide +kernel
theorem c4814tr_closed : every (GhostNGram.checkLocal c4814M c4814S 2) c4814tr.values = true := by
  decide +kernel
theorem c4814t_closed : every (GhostNGram.checkLocal c4814M c4814S 2) c4814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c4814tl c4814tr (by decide +kernel) c4814tl_closed c4814tr_closed
noncomputable def c4814 : VerifiedNonhalting4 := ⟨c4814M,
  GhostNGram.check_neverHalts c4814M c4814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4814t_closed)⟩
noncomputable def c4815M : Machine 4 := unpackMachine4 6145855497
noncomputable def c4815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cfc0f3ff7ffd0fcbcfc03c7cf000c0cf033f03fd
noncomputable def c4815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4815t⟩
theorem c4815t_closed : every (GhostNGram.checkLocal c4815M c4815S 1) c4815t.values = true := by
  decide +kernel
noncomputable def c4815 : VerifiedNonhalting4 := ⟨c4815M,
  GhostNGram.check_neverHalts c4815M c4815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4815t_closed)⟩
noncomputable def c4816M : Machine 4 := unpackMachine4 6212967497
noncomputable def c4816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0f133c7cf133f3cfc00c00fcc3f00f1
noncomputable def c4816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fff3b033303f3ce3fcbff20f38fce
noncomputable def c4816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4816tl c4816tr
noncomputable def c4816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4816t⟩
theorem c4816tl_closed : every (GhostNGram.checkLocal c4816M c4816S 1) c4816tl.values = true := by
  decide +kernel
theorem c4816tr_closed : every (GhostNGram.checkLocal c4816M c4816S 1) c4816tr.values = true := by
  decide +kernel
theorem c4816t_closed : every (GhostNGram.checkLocal c4816M c4816S 1) c4816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4816tl c4816tr (by decide +kernel) c4816tl_closed c4816tr_closed
noncomputable def c4816 : VerifiedNonhalting4 := ⟨c4816M,
  GhostNGram.check_neverHalts c4816M c4816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4816t_closed)⟩
noncomputable def c4817M : Machine 4 := unpackMachine4 6222567497
noncomputable def c4817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcbcf10fcb3f203c70f100c0cfcf3f0cf1
noncomputable def c4817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33c00ff03c0cfff380330f3b3ce3f3b033
noncomputable def c4817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4817tl c4817tr
noncomputable def c4817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4817t⟩
theorem c4817tl_closed : every (GhostNGram.checkLocal c4817M c4817S 1) c4817tl.values = true := by
  decide +kernel
theorem c4817tr_closed : every (GhostNGram.checkLocal c4817M c4817S 1) c4817tr.values = true := by
  decide +kernel
theorem c4817t_closed : every (GhostNGram.checkLocal c4817M c4817S 1) c4817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4817tl c4817tr (by decide +kernel) c4817tl_closed c4817tr_closed
noncomputable def c4817 : VerifiedNonhalting4 := ⟨c4817M,
  GhostNGram.check_neverHalts c4817M c4817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4817t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
