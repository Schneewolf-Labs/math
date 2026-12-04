import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c4551M : Machine 4 := unpackMachine4 1438567497
noncomputable def c4551tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f33fcf0f30fc33f03f0cfc00f000c3030c3c303c
noncomputable def c4551tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff133c83f1cfc4ff1c3c4cf1fff303103c7cf1
noncomputable def c4551tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c4551tll c4551tlr
noncomputable def c4551trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f303ff38c03f00c3cecf38ff20fcb3f2ffc8fce
noncomputable def c4551trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccf0c3f30ffc0cc0ff03cf0f
noncomputable def c4551tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c4551trl c4551trr
noncomputable def c4551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4551tl c4551tr
noncomputable def c4551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4551t⟩
theorem c4551tll_closed : every (GhostNGram.checkLocal c4551M c4551S 1) c4551tll.values = true := by
  decide +kernel
theorem c4551tlr_closed : every (GhostNGram.checkLocal c4551M c4551S 1) c4551tlr.values = true := by
  decide +kernel
theorem c4551tl_closed : every (GhostNGram.checkLocal c4551M c4551S 1) c4551tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c4551tll c4551tlr (by decide +kernel) c4551tll_closed c4551tlr_closed
theorem c4551trl_closed : every (GhostNGram.checkLocal c4551M c4551S 1) c4551trl.values = true := by
  decide +kernel
theorem c4551trr_closed : every (GhostNGram.checkLocal c4551M c4551S 1) c4551trr.values = true := by
  decide +kernel
theorem c4551tr_closed : every (GhostNGram.checkLocal c4551M c4551S 1) c4551tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c4551trl c4551trr (by decide +kernel) c4551trl_closed c4551trr_closed
theorem c4551t_closed : every (GhostNGram.checkLocal c4551M c4551S 1) c4551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4551tl c4551tr (by decide +kernel) c4551tl_closed c4551tr_closed
noncomputable def c4551 : VerifiedNonhalting4 := ⟨c4551M,
  GhostNGram.check_neverHalts c4551M c4551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4551t_closed)⟩
noncomputable def c4552M : Machine 4 := unpackMachine4 1502567497
noncomputable def c4552tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6e26000db71b8700778a83b50000db72ad400036dc9b500000600003800369400000000600ed400001804350000060000700778a8
noncomputable def c4552tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2adc0ef1bb9c4da000ee840000ef1bb93b703bc6ee40768003ba13b6a3bc5b72ada8ef16dc0000000ca05a868003ba1
noncomputable def c4552tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 955193052) c4552tll c4552tlr
noncomputable def c4552trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b56de37ae2ab5001dd4d9b89807753601db78deb880038077536000178dce08edc00779aaab7001de6a8ed40077536
noncomputable def c4552trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2adc0eea74f01da01dd11db5680774473b703ba9d3c0768eeac236a1a000103f136800040f00003ba9c7db568eeac23
noncomputable def c4552tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31809602575) c4552trl c4552trr
noncomputable def c4552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c4552tl c4552tr
noncomputable def c4552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xee3bc40018000), (unpackWindows 13 3 5 0x55b83b7156d4edab7136d5b89b5a8680edab5076a00038000), c4552t⟩
theorem c4552tll_closed : every (GhostNGram.checkLocal c4552M c4552S 2) c4552tll.values = true := by
  decide +kernel
theorem c4552tlr_closed : every (GhostNGram.checkLocal c4552M c4552S 2) c4552tlr.values = true := by
  decide +kernel
theorem c4552tl_closed : every (GhostNGram.checkLocal c4552M c4552S 2) c4552tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 955193052) c4552tll c4552tlr (by decide +kernel) c4552tll_closed c4552tlr_closed
theorem c4552trl_closed : every (GhostNGram.checkLocal c4552M c4552S 2) c4552trl.values = true := by
  decide +kernel
theorem c4552trr_closed : every (GhostNGram.checkLocal c4552M c4552S 2) c4552trr.values = true := by
  decide +kernel
theorem c4552tr_closed : every (GhostNGram.checkLocal c4552M c4552S 2) c4552tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31809602575) c4552trl c4552trr (by decide +kernel) c4552trl_closed c4552trr_closed
theorem c4552t_closed : every (GhostNGram.checkLocal c4552M c4552S 2) c4552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c4552tl c4552tr (by decide +kernel) c4552tl_closed c4552tr_closed
noncomputable def c4552 : VerifiedNonhalting4 := ⟨c4552M,
  GhostNGram.check_neverHalts c4552M c4552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4552t_closed)⟩
noncomputable def c4553M : Machine 4 := unpackMachine4 1694567497
noncomputable def c4553tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3f003fc303f0f3cc003f030fc0cc30f30c3c030000c0c030030c0cf30
noncomputable def c4553tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3cf3cf0fc3c0f0f33c3cff0f00c3c330f0c03c33fc3cff0f00f3cc3c
noncomputable def c4553tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200688) c4553tlll c4553tllr
noncomputable def c4553tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cffc0fff3f3fc0cff0f3fc33ff03cfc30ff0ccfcf03f030fcf33f3c3fc
noncomputable def c4553tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcff1f3fc7fcf1cf3c4fcf103fc4f0f1fc3c430f1ffff000f1cc3c43cf1
noncomputable def c4553tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c4553tlrl c4553tlrr
noncomputable def c4553tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c4553tll c4553tlr
noncomputable def c4553trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3ce0cf3803ce3ffcbfff230f380ff20ffcbfff1cffc4fff100fcb3ff2
noncomputable def c4553trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf030fc0f30033ff3bffcecf00fcfce0ff380fce3cf3bf3ce33f3b3fce
noncomputable def c4553trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c4553trll c4553trlr
noncomputable def c4553trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0fcfc3ccf0f3f03c0f0ff3c3f300f3c03f33c33fc0fff03cff0f3c0f
noncomputable def c4553trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcffff3ff3cfccf3cf3cfcff3f3ccf3f33cf0cfffc3f30cffc33ffccf
noncomputable def c4553trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65295) c4553trrl c4553trrr
noncomputable def c4553tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212739) c4553trl c4553trr
noncomputable def c4553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c4553tl c4553tr
noncomputable def c4553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 7 3 2 0x3f3f30fc300), c4553t⟩
theorem c4553tlll_closed : every (GhostNGram.checkLocal c4553M c4553S 2) c4553tlll.values = true := by
  decide +kernel
theorem c4553tllr_closed : every (GhostNGram.checkLocal c4553M c4553S 2) c4553tllr.values = true := by
  decide +kernel
theorem c4553tll_closed : every (GhostNGram.checkLocal c4553M c4553S 2) c4553tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200688) c4553tlll c4553tllr (by decide +kernel) c4553tlll_closed c4553tllr_closed
theorem c4553tlrl_closed : every (GhostNGram.checkLocal c4553M c4553S 2) c4553tlrl.values = true := by
  decide +kernel
theorem c4553tlrr_closed : every (GhostNGram.checkLocal c4553M c4553S 2) c4553tlrr.values = true := by
  decide +kernel
theorem c4553tlr_closed : every (GhostNGram.checkLocal c4553M c4553S 2) c4553tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c4553tlrl c4553tlrr (by decide +kernel) c4553tlrl_closed c4553tlrr_closed
theorem c4553tl_closed : every (GhostNGram.checkLocal c4553M c4553S 2) c4553tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c4553tll c4553tlr (by decide +kernel) c4553tll_closed c4553tlr_closed
theorem c4553trll_closed : every (GhostNGram.checkLocal c4553M c4553S 2) c4553trll.values = true := by
  decide +kernel
theorem c4553trlr_closed : every (GhostNGram.checkLocal c4553M c4553S 2) c4553trlr.values = true := by
  decide +kernel
theorem c4553trl_closed : every (GhostNGram.checkLocal c4553M c4553S 2) c4553trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c4553trll c4553trlr (by decide +kernel) c4553trll_closed c4553trlr_closed
theorem c4553trrl_closed : every (GhostNGram.checkLocal c4553M c4553S 2) c4553trrl.values = true := by
  decide +kernel
theorem c4553trrr_closed : every (GhostNGram.checkLocal c4553M c4553S 2) c4553trrr.values = true := by
  decide +kernel
theorem c4553trr_closed : every (GhostNGram.checkLocal c4553M c4553S 2) c4553trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65295) c4553trrl c4553trrr (by decide +kernel) c4553trrl_closed c4553trrr_closed
theorem c4553tr_closed : every (GhostNGram.checkLocal c4553M c4553S 2) c4553tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212739) c4553trl c4553trr (by decide +kernel) c4553trl_closed c4553trr_closed
theorem c4553t_closed : every (GhostNGram.checkLocal c4553M c4553S 2) c4553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c4553tl c4553tr (by decide +kernel) c4553tl_closed c4553tr_closed
noncomputable def c4553 : VerifiedNonhalting4 := ⟨c4553M,
  GhostNGram.check_neverHalts c4553M c4553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4553t_closed)⟩
noncomputable def c4554M : Machine 4 := unpackMachine4 1822567497
noncomputable def c4554tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4351555a2a000755568a8435168d62a10d42a758a8001ca9d62a10d400758a8001c01d62a10d4000018000000000600ed40000180000e000da510d456358a8
noncomputable def c4554tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b513ac5b510d44eb16d43b511ac5b510d446b16d4000f3ac5b50ed40eb16d443503ac5b510d400036d4001d655a2a0ed400036d4000e3ac5b50003c6b16d4
noncomputable def c4554tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1156513622184) c4554tlll c4554tllr
noncomputable def c4554tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b513aaa7610d44eaa9d843503aaa760ed446aa9d843511aaa760ed459536d44351654db50ed455536d43b50ab45b510d42ad16d44351554db50ed40eaa9d8
noncomputable def c4554tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1db654ea85a86d953aa16a1aab46a84076d553aa16a1b554ea85a868eb1aa16a1b1ac6a840768003aa14350ab2a76000000032816a1a000ea85a86ceb1aa1
noncomputable def c4554tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019025861080) c4554tlrl c4554tlrr
noncomputable def c4554tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 984422100) c4554tll c4554tlr
noncomputable def c4554trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b5168d54d90d45a35536435001d54d8ed45635536435158d54d80005a35382000e01d54d8000006538200013ac6ae40002ad1ab9000158d4e08ed40075536
noncomputable def c4554trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3aa9c7c0004eaa71f435165594d8076800040f6a1a000103d0d45556536000f65594d8003d5565363b50a9d54d90d42a755363b5155594d8ed45956536
noncomputable def c4554trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 984044854) c4554trll c4554trlr
noncomputable def c4554trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1db58d511da86d6354476a1aab2ac8c07680754476a1a01d511c076ceaab236a1b3aaac8c076c6aab2301da3aaac8da868eaab236a1b1aaac8c076aacab23
noncomputable def c4554trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1a86ceaa44f6a1aab2913da86d9564476a1a3aa913da86c6aa44f01db555911da86d5564476a1b68d511c076aa754476a1aa9d511c076d956447
noncomputable def c4554trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31904191559) c4554trrl c4554trrr
noncomputable def c4554tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 44869407) c4554trl c4554trr
noncomputable def c4554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 15407801) c4554tl c4554tr
noncomputable def c4554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x2cab555654eb68d6b1a8075b2a7554d568ceb18d623ac55654eaa8d543aa80018000), (unpackWindows 6 3 5 0x1a8680ed435076a00038000), c4554t⟩
theorem c4554tlll_closed : every (GhostNGram.checkLocal c4554M c4554S 2) c4554tlll.values = true := by
  decide +kernel
theorem c4554tllr_closed : every (GhostNGram.checkLocal c4554M c4554S 2) c4554tllr.values = true := by
  decide +kernel
theorem c4554tll_closed : every (GhostNGram.checkLocal c4554M c4554S 2) c4554tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1156513622184) c4554tlll c4554tllr (by decide +kernel) c4554tlll_closed c4554tllr_closed
theorem c4554tlrl_closed : every (GhostNGram.checkLocal c4554M c4554S 2) c4554tlrl.values = true := by
  decide +kernel
theorem c4554tlrr_closed : every (GhostNGram.checkLocal c4554M c4554S 2) c4554tlrr.values = true := by
  decide +kernel
theorem c4554tlr_closed : every (GhostNGram.checkLocal c4554M c4554S 2) c4554tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019025861080) c4554tlrl c4554tlrr (by decide +kernel) c4554tlrl_closed c4554tlrr_closed
theorem c4554tl_closed : every (GhostNGram.checkLocal c4554M c4554S 2) c4554tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 984422100) c4554tll c4554tlr (by decide +kernel) c4554tll_closed c4554tlr_closed
theorem c4554trll_closed : every (GhostNGram.checkLocal c4554M c4554S 2) c4554trll.values = true := by
  decide +kernel
theorem c4554trlr_closed : every (GhostNGram.checkLocal c4554M c4554S 2) c4554trlr.values = true := by
  decide +kernel
theorem c4554trl_closed : every (GhostNGram.checkLocal c4554M c4554S 2) c4554trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 984044854) c4554trll c4554trlr (by decide +kernel) c4554trll_closed c4554trlr_closed
theorem c4554trrl_closed : every (GhostNGram.checkLocal c4554M c4554S 2) c4554trrl.values = true := by
  decide +kernel
theorem c4554trrr_closed : every (GhostNGram.checkLocal c4554M c4554S 2) c4554trrr.values = true := by
  decide +kernel
theorem c4554trr_closed : every (GhostNGram.checkLocal c4554M c4554S 2) c4554trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31904191559) c4554trrl c4554trrr (by decide +kernel) c4554trrl_closed c4554trrr_closed
theorem c4554tr_closed : every (GhostNGram.checkLocal c4554M c4554S 2) c4554tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 44869407) c4554trl c4554trr (by decide +kernel) c4554trl_closed c4554trr_closed
theorem c4554t_closed : every (GhostNGram.checkLocal c4554M c4554S 2) c4554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 15407801) c4554tl c4554tr (by decide +kernel) c4554tl_closed c4554tr_closed
noncomputable def c4554 : VerifiedNonhalting4 := ⟨c4554M,
  GhostNGram.check_neverHalts c4554M c4554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4554t_closed)⟩
noncomputable def c4555M : Machine 4 := unpackMachine4 2078567497
noncomputable def c4555tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfccff303cc3f0cfcc3c03f000c303003c33f0
noncomputable def c4555tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff10fc83f1cfc4ff1c3c4cf1fff3c3103c7cf1
noncomputable def c4555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c4555tll c4555tlr
noncomputable def c4555trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333ccccfceff38c33f3383ce3fcbff2333b3ce
noncomputable def c4555trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccf0c3f30ffcccc0ff03cf0f
noncomputable def c4555tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c4555trl c4555trr
noncomputable def c4555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4555tl c4555tr
noncomputable def c4555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4555t⟩
theorem c4555tll_closed : every (GhostNGram.checkLocal c4555M c4555S 1) c4555tll.values = true := by
  decide +kernel
theorem c4555tlr_closed : every (GhostNGram.checkLocal c4555M c4555S 1) c4555tlr.values = true := by
  decide +kernel
theorem c4555tl_closed : every (GhostNGram.checkLocal c4555M c4555S 1) c4555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c4555tll c4555tlr (by decide +kernel) c4555tll_closed c4555tlr_closed
theorem c4555trl_closed : every (GhostNGram.checkLocal c4555M c4555S 1) c4555trl.values = true := by
  decide +kernel
theorem c4555trr_closed : every (GhostNGram.checkLocal c4555M c4555S 1) c4555trr.values = true := by
  decide +kernel
theorem c4555tr_closed : every (GhostNGram.checkLocal c4555M c4555S 1) c4555tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c4555trl c4555trr (by decide +kernel) c4555trl_closed c4555trr_closed
theorem c4555t_closed : every (GhostNGram.checkLocal c4555M c4555S 1) c4555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4555tl c4555tr (by decide +kernel) c4555tl_closed c4555tr_closed
noncomputable def c4555 : VerifiedNonhalting4 := ⟨c4555M,
  GhostNGram.check_neverHalts c4555M c4555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4555t_closed)⟩
noncomputable def c4556M : Machine 4 := unpackMachine4 2142567497
noncomputable def c4556tllll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xa4547d77d73065151f5df5cc002547d77d7304635000df5cc000147d77d7301d151f5df5cc000070000d1140005000df5cc0a44a000003000000000000c00744a000003006512800000c0002540037d730
noncomputable def c4556tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1ce7d77d76844a39f5df5da1945c7d77d7481d171f5df5d20a45c7d77d74885171f5df5d22364e7d77d74846139f5df5d21128e7d77d74846351f5df5cc001ce7d77d74825939f5df5d20001c7d77d748
noncomputable def c4556tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 585303068235568) c4556tllll c4556tlllr
noncomputable def c4556tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x2144a0df5d17c0096437d745f0a44a0df5d17c0001c37d745f0744a0df5d17c6512837d745f1944a0000d17c85128000345f0744a0000d17c8d939f5df5da1184e7d77d76829128000345f118d90000d17c
noncomputable def c4556tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x4636577d745f074615df5d17c6512977d745f2144a5df5d17c0096577d745f000075df5d17c1d12977d745f194610df5d17c1d18437d745f0a4610df5d17c8518437d745f0a44a5df5d17c
noncomputable def c4556tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 308795497894268) c4556tllrl c4556tllrr
noncomputable def c4556tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 165263856621416) c4556tlll c4556tllr
noncomputable def c4556tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x2144a5df5df390096577d77ce4a44a5df5df390001d77d77ce4744a5df5df396512977d77ce512910000df292594400037ca400000000c5016518577d745f214615df5d17c0074400037ca636510000df29
noncomputable def c4556tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x95df5df510074577d77d4614630df5df512918c37d77d4594630df5df510000177d77d4400000df5df510002437d77d4594615df5df391d18577d77ce4a4615df5df398518577d77ce474630df5df51
noncomputable def c4556tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 308796840075065) c4556tlrll c4556tlrlr
noncomputable def c4556tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x236515df5df714614577d77dc512915df5df710000177d77dc401d15df5df712594577d77dc4a4635df5df516518d77d77d4518515df5df512594577d77d4636515df5df511d18d77d77d4614635df5df51
noncomputable def c4556tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x6518c00df64ca14630037d93246145f5df84a874630037d9322918c00df64c912917d77e12a25945f5df84a800007d77da2600001f5df1c0800007d77d21e00745f5df84aa36517d77e12a
noncomputable def c4556tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 3229442) c4556tlrrl c4556tlrrr
noncomputable def c4556tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 301890532663121) c4556tlrl c4556tlrr
noncomputable def c4556tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 180738095174012) c4556tll c4556tlr
noncomputable def c4556trlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x744a7d77cc4629129f5df311918d90037cc468512800df311802590037cc460001df5df3118744a0037cc462912800df311a14637d77d9322918df5df64c994637d77d9320001c00df3119944a0037cc46
noncomputable def c4556trllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x194637d77d2668518df5df499874637d77d26600025f5df652800097d77d2662918df5df4998a4617d77cc4665185f5df311918d97d77cc4685129f5df311802597d77cc461d185f5df311a14617d77cc46
noncomputable def c4556trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 444522630204486) c4556trlll c4556trllr
noncomputable def c4556trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x5df68903007440000283d18517d77da8e25945f5df6a3a36517d77da8e0000177d2240d18517d77d28600745f5df6a3896517d77d28600745f5df4a1912917d77d2868d945f5df4a1912917d77da8e
noncomputable def c4556trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x44a4577cc8cac96515df3232b8d94437cc8cad18510df3232b0074577cc8cac01d10df3232b44a4437cc8cac00005df3141f8d9440000283c00000df3141f0000177d2709c96510df3232b
noncomputable def c4556trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 301888956271119) c4556trlrl c4556trlrr
noncomputable def c4556trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 40759712106) c4556trll c4556trlr
noncomputable def c4556trrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x214615df48e470001d77da391ca4615df48e474636577d2391c74615df48e476518577d2391d944a5df48e478512977d2391c744a5df48e474614577cc8cac00075df48e472912977d2391c02595df48e47
noncomputable def c4556trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x44a4400df297c96510037ca5f6518577da391e14615df68e470074400df297d18d95df68e471d18577da391e144a5df68e472912977da391d944a5df68e470096577da391ca4615df68e47
noncomputable def c4556trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 127862752841287) c4556trrll c4556trrlr
noncomputable def c4556trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x95df314671d18d77cc519d94630df314671d18c37cc519ca4630df314678518c37cc519e36517d77ca5f46145f5df297d12917d77ca5f4614400df297c01d17d77ca5f25945f5df297c00090df31467
noncomputable def c4556trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x8d94577d2723d18515df49c8f0074577d2723d12915df49c8f2594577d2723c96515df314878d94577cc521c01d15df314876518d77cc519e14635df3146744a4577cc521d18515df31487
noncomputable def c4556trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 180746684929127) c4556trrrl c4556trrrr
noncomputable def c4556trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 622671477328479) c4556trrl c4556trrr
noncomputable def c4556tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 622673049887531) c4556trl c4556trr
noncomputable def c4556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 127970655590706) c4556tl c4556tr
noncomputable def c4556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x7d77c00df5df5c37d70000c0000), (unpackWindows 22 3 6 0x8518d94632918c746385185946129184746146364025946146365125945129100746144a65128a44a1d12800090001c0000), c4556t⟩
theorem c4556tllll_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556tllll.values = true := by
  decide +kernel
theorem c4556tlllr_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556tlllr.values = true := by
  decide +kernel
theorem c4556tlll_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 585303068235568) c4556tllll c4556tlllr (by decide +kernel) c4556tllll_closed c4556tlllr_closed
theorem c4556tllrl_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556tllrl.values = true := by
  decide +kernel
theorem c4556tllrr_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556tllrr.values = true := by
  decide +kernel
theorem c4556tllr_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 308795497894268) c4556tllrl c4556tllrr (by decide +kernel) c4556tllrl_closed c4556tllrr_closed
theorem c4556tll_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 165263856621416) c4556tlll c4556tllr (by decide +kernel) c4556tlll_closed c4556tllr_closed
theorem c4556tlrll_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556tlrll.values = true := by
  decide +kernel
theorem c4556tlrlr_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556tlrlr.values = true := by
  decide +kernel
theorem c4556tlrl_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 308796840075065) c4556tlrll c4556tlrlr (by decide +kernel) c4556tlrll_closed c4556tlrlr_closed
theorem c4556tlrrl_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556tlrrl.values = true := by
  decide +kernel
theorem c4556tlrrr_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556tlrrr.values = true := by
  decide +kernel
theorem c4556tlrr_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 3229442) c4556tlrrl c4556tlrrr (by decide +kernel) c4556tlrrl_closed c4556tlrrr_closed
theorem c4556tlr_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 301890532663121) c4556tlrl c4556tlrr (by decide +kernel) c4556tlrl_closed c4556tlrr_closed
theorem c4556tl_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 180738095174012) c4556tll c4556tlr (by decide +kernel) c4556tll_closed c4556tlr_closed
theorem c4556trlll_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556trlll.values = true := by
  decide +kernel
theorem c4556trllr_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556trllr.values = true := by
  decide +kernel
theorem c4556trll_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 444522630204486) c4556trlll c4556trllr (by decide +kernel) c4556trlll_closed c4556trllr_closed
theorem c4556trlrl_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556trlrl.values = true := by
  decide +kernel
theorem c4556trlrr_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556trlrr.values = true := by
  decide +kernel
theorem c4556trlr_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 301888956271119) c4556trlrl c4556trlrr (by decide +kernel) c4556trlrl_closed c4556trlrr_closed
theorem c4556trl_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 40759712106) c4556trll c4556trlr (by decide +kernel) c4556trll_closed c4556trlr_closed
theorem c4556trrll_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556trrll.values = true := by
  decide +kernel
theorem c4556trrlr_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556trrlr.values = true := by
  decide +kernel
theorem c4556trrl_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 127862752841287) c4556trrll c4556trrlr (by decide +kernel) c4556trrll_closed c4556trrlr_closed
theorem c4556trrrl_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556trrrl.values = true := by
  decide +kernel
theorem c4556trrrr_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556trrrr.values = true := by
  decide +kernel
theorem c4556trrr_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 180746684929127) c4556trrrl c4556trrrr (by decide +kernel) c4556trrrl_closed c4556trrrr_closed
theorem c4556trr_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 622671477328479) c4556trrl c4556trrr (by decide +kernel) c4556trrl_closed c4556trrr_closed
theorem c4556tr_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 622673049887531) c4556trl c4556trr (by decide +kernel) c4556trl_closed c4556trr_closed
theorem c4556t_closed : every (GhostNGram.checkLocal c4556M c4556S 2) c4556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 127970655590706) c4556tl c4556tr (by decide +kernel) c4556tl_closed c4556tr_closed
noncomputable def c4556 : VerifiedNonhalting4 := ⟨c4556M,
  GhostNGram.check_neverHalts c4556M c4556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4556t_closed)⟩
noncomputable def c4557M : Machine 4 := unpackMachine4 2334567497
noncomputable def c4557tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33fc3cff0f0fc00ff0c3fc003f0c0fc3c030000c0c030033c0c3f0
noncomputable def c4557tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cfccf3f00cfc333f3ccfc303f3c0fcf00f0cf3cf3cf030fc
noncomputable def c4557tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49212) c4557tlll c4557tllr
noncomputable def c4557tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffff000f1f3ff03ffc3fff0f3fcfcff3c3fcff3f0c3fc0cff0cffc
noncomputable def c4557tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff1fffc7cff10ffc73ff100fc40ff1cc3c4f0f1fc3c4cff1
noncomputable def c4557tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c4557tlrl c4557tlrr
noncomputable def c4557tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64764) c4557tll c4557tlr
noncomputable def c4557trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3bf3cef0f3833ceccf3bfff200f3b3ff203fc83ff23ffc8c3ce
noncomputable def c4557trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f333fccf303303ccc3f33cff38ffce33f3bcfce0ff3bffce
noncomputable def c4557trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c4557trll c4557trlr
noncomputable def c4557trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff0fffc3fcf0f0fc3f3f0f3c03c0f0fccfcf3ff3cc03ccf0f
noncomputable def c4557trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3cf3cffcf3f3fcf3f33ffccf3c33ff0cfcf33f33cf
noncomputable def c4557trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209103) c4557trrl c4557trrr
noncomputable def c4557tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261939) c4557trl c4557trr
noncomputable def c4557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c4557tl c4557tr
noncomputable def c4557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 7 3 2 0x3f3f30fc300), c4557t⟩
theorem c4557tlll_closed : every (GhostNGram.checkLocal c4557M c4557S 2) c4557tlll.values = true := by
  decide +kernel
theorem c4557tllr_closed : every (GhostNGram.checkLocal c4557M c4557S 2) c4557tllr.values = true := by
  decide +kernel
theorem c4557tll_closed : every (GhostNGram.checkLocal c4557M c4557S 2) c4557tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49212) c4557tlll c4557tllr (by decide +kernel) c4557tlll_closed c4557tllr_closed
theorem c4557tlrl_closed : every (GhostNGram.checkLocal c4557M c4557S 2) c4557tlrl.values = true := by
  decide +kernel
theorem c4557tlrr_closed : every (GhostNGram.checkLocal c4557M c4557S 2) c4557tlrr.values = true := by
  decide +kernel
theorem c4557tlr_closed : every (GhostNGram.checkLocal c4557M c4557S 2) c4557tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c4557tlrl c4557tlrr (by decide +kernel) c4557tlrl_closed c4557tlrr_closed
theorem c4557tl_closed : every (GhostNGram.checkLocal c4557M c4557S 2) c4557tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64764) c4557tll c4557tlr (by decide +kernel) c4557tll_closed c4557tlr_closed
theorem c4557trll_closed : every (GhostNGram.checkLocal c4557M c4557S 2) c4557trll.values = true := by
  decide +kernel
theorem c4557trlr_closed : every (GhostNGram.checkLocal c4557M c4557S 2) c4557trlr.values = true := by
  decide +kernel
theorem c4557trl_closed : every (GhostNGram.checkLocal c4557M c4557S 2) c4557trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c4557trll c4557trlr (by decide +kernel) c4557trll_closed c4557trlr_closed
theorem c4557trrl_closed : every (GhostNGram.checkLocal c4557M c4557S 2) c4557trrl.values = true := by
  decide +kernel
theorem c4557trrr_closed : every (GhostNGram.checkLocal c4557M c4557S 2) c4557trrr.values = true := by
  decide +kernel
theorem c4557trr_closed : every (GhostNGram.checkLocal c4557M c4557S 2) c4557trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209103) c4557trrl c4557trrr (by decide +kernel) c4557trrl_closed c4557trrr_closed
theorem c4557tr_closed : every (GhostNGram.checkLocal c4557M c4557S 2) c4557tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261939) c4557trl c4557trr (by decide +kernel) c4557trl_closed c4557trr_closed
theorem c4557t_closed : every (GhostNGram.checkLocal c4557M c4557S 2) c4557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c4557tl c4557tr (by decide +kernel) c4557tl_closed c4557tr_closed
noncomputable def c4557 : VerifiedNonhalting4 := ⟨c4557M,
  GhostNGram.check_neverHalts c4557M c4557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4557t_closed)⟩
noncomputable def c4558M : Machine 4 := unpackMachine4 1316967497
noncomputable def c4558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc0f0fc83fe3ff80f133c4cfc00c3030f3f3cf1
noncomputable def c4558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4558t⟩
theorem c4558t_closed : every (GhostNGram.checkLocal c4558M c4558S 1) c4558t.values = true := by
  decide +kernel
noncomputable def c4558 : VerifiedNonhalting4 := ⟨c4558M,
  GhostNGram.check_neverHalts c4558M c4558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4558t_closed)⟩
noncomputable def c4559M : Machine 4 := unpackMachine4 1320191497
noncomputable def c4559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc334ccd3034cf1f3c40cd03c7cfc30c4c3000c303033f30f1
noncomputable def c4559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc0fcffb0fe0ff8ffec0fbff200fb3f2c0c83f23fc80fe
noncomputable def c4559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4559tl c4559tr
noncomputable def c4559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4559t⟩
theorem c4559tl_closed : every (GhostNGram.checkLocal c4559M c4559S 1) c4559tl.values = true := by
  decide +kernel
theorem c4559tr_closed : every (GhostNGram.checkLocal c4559M c4559S 1) c4559tr.values = true := by
  decide +kernel
theorem c4559t_closed : every (GhostNGram.checkLocal c4559M c4559S 1) c4559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4559tl c4559tr (by decide +kernel) c4559tl_closed c4559tr_closed
noncomputable def c4559 : VerifiedNonhalting4 := ⟨c4559M,
  GhostNGram.check_neverHalts c4559M c4559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4559t_closed)⟩
noncomputable def c4560M : Machine 4 := unpackMachine4 1320199497
noncomputable def c4560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf334cf1f3c4ccdf3f00f100c303033f30f1
noncomputable def c4560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3ffbffec03c3fecfc8ff2ffcb3fe
noncomputable def c4560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4560tl c4560tr
noncomputable def c4560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4560t⟩
theorem c4560tl_closed : every (GhostNGram.checkLocal c4560M c4560S 1) c4560tl.values = true := by
  decide +kernel
theorem c4560tr_closed : every (GhostNGram.checkLocal c4560M c4560S 1) c4560tr.values = true := by
  decide +kernel
theorem c4560t_closed : every (GhostNGram.checkLocal c4560M c4560S 1) c4560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4560tl c4560tr (by decide +kernel) c4560tl_closed c4560tr_closed
noncomputable def c4560 : VerifiedNonhalting4 := ⟨c4560M,
  GhostNGram.check_neverHalts c4560M c4560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4560t_closed)⟩
noncomputable def c4561M : Machine 4 := unpackMachine4 1320231497
noncomputable def c4561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cffefffbf3e0cf8f3e0ffbccdf3c4ccd03c4030c0c0cfc33c43f2
noncomputable def c4561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4561t⟩
theorem c4561t_closed : every (GhostNGram.checkLocal c4561M c4561S 1) c4561t.values = true := by
  decide +kernel
noncomputable def c4561 : VerifiedNonhalting4 := ⟨c4561M,
  GhostNGram.check_neverHalts c4561M c4561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4561t_closed)⟩
noncomputable def c4562M : Machine 4 := unpackMachine4 1320263497
noncomputable def c4562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f4cf1f3c7c3100c303033f00f1
noncomputable def c4562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cffefffbcfef3f43f233f83fe
noncomputable def c4562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4562tl c4562tr
noncomputable def c4562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4562t⟩
theorem c4562tl_closed : every (GhostNGram.checkLocal c4562M c4562S 1) c4562tl.values = true := by
  decide +kernel
theorem c4562tr_closed : every (GhostNGram.checkLocal c4562M c4562S 1) c4562tr.values = true := by
  decide +kernel
theorem c4562t_closed : every (GhostNGram.checkLocal c4562M c4562S 1) c4562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4562tl c4562tr (by decide +kernel) c4562tl_closed c4562tr_closed
noncomputable def c4562 : VerifiedNonhalting4 := ⟨c4562M,
  GhostNGram.check_neverHalts c4562M c4562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4562t_closed)⟩
noncomputable def c4563M : Machine 4 := unpackMachine4 1320271497
noncomputable def c4563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4cf1f3c7c3d33f3c3100c3030f0c00f1
noncomputable def c4563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0ff8ffefff8cfef0c83f2f0fbcfe
noncomputable def c4563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4563tl c4563tr
noncomputable def c4563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4563t⟩
theorem c4563tl_closed : every (GhostNGram.checkLocal c4563M c4563S 1) c4563tl.values = true := by
  decide +kernel
theorem c4563tr_closed : every (GhostNGram.checkLocal c4563M c4563S 1) c4563tr.values = true := by
  decide +kernel
theorem c4563t_closed : every (GhostNGram.checkLocal c4563M c4563S 1) c4563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4563tl c4563tr (by decide +kernel) c4563tl_closed c4563tr_closed
noncomputable def c4563 : VerifiedNonhalting4 := ⟨c4563M,
  GhostNGram.check_neverHalts c4563M c4563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4563t_closed)⟩
noncomputable def c4564M : Machine 4 := unpackMachine4 1320279497
noncomputable def c4564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef03c3fef3f43f23ff8cf1f3c4cfc00c303003c4cfd
noncomputable def c4564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4564t⟩
theorem c4564t_closed : every (GhostNGram.checkLocal c4564M c4564S 1) c4564t.values = true := by
  decide +kernel
noncomputable def c4564 : VerifiedNonhalting4 := ⟨c4564M,
  GhostNGram.check_neverHalts c4564M c4564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4564t_closed)⟩
noncomputable def c4565M : Machine 4 := unpackMachine4 1320311497
noncomputable def c4565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef03c3fef3f43f23ff8cf1f3c4cfc00c303003c4cfd
noncomputable def c4565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4565t⟩
theorem c4565t_closed : every (GhostNGram.checkLocal c4565M c4565S 1) c4565t.values = true := by
  decide +kernel
noncomputable def c4565 : VerifiedNonhalting4 := ⟨c4565M,
  GhostNGram.check_neverHalts c4565M c4565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4565t_closed)⟩
noncomputable def c4566M : Machine 4 := unpackMachine4 1320319497
noncomputable def c4566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0fcbcf1c3c4cf133f4cfcf3f00fc00c3030c3f00f1
noncomputable def c4566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff03c3cfcf3cffefff83fe3fcbff2cff8c0f
noncomputable def c4566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4566tl c4566tr
noncomputable def c4566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4566t⟩
theorem c4566tl_closed : every (GhostNGram.checkLocal c4566M c4566S 1) c4566tl.values = true := by
  decide +kernel
theorem c4566tr_closed : every (GhostNGram.checkLocal c4566M c4566S 1) c4566tr.values = true := by
  decide +kernel
theorem c4566t_closed : every (GhostNGram.checkLocal c4566M c4566S 1) c4566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4566tl c4566tr (by decide +kernel) c4566tl_closed c4566tr_closed
noncomputable def c4566 : VerifiedNonhalting4 := ⟨c4566M,
  GhostNGram.check_neverHalts c4566M c4566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4566t_closed)⟩
noncomputable def c4567M : Machine 4 := unpackMachine4 1323391497
noncomputable def c4567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c8ccd33c7cf1f337cfc03c7c3000c303033f30f1
noncomputable def c4567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfffbc0f0ffb3fe3ffbc3e33fbff2cfc8ff2c0fbcfe
noncomputable def c4567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4567tl c4567tr
noncomputable def c4567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4567t⟩
theorem c4567tl_closed : every (GhostNGram.checkLocal c4567M c4567S 1) c4567tl.values = true := by
  decide +kernel
theorem c4567tr_closed : every (GhostNGram.checkLocal c4567M c4567S 1) c4567tr.values = true := by
  decide +kernel
theorem c4567t_closed : every (GhostNGram.checkLocal c4567M c4567S 1) c4567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4567tl c4567tr (by decide +kernel) c4567tl_closed c4567tr_closed
noncomputable def c4567 : VerifiedNonhalting4 := ⟨c4567M,
  GhostNGram.check_neverHalts c4567M c4567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4567t_closed)⟩
noncomputable def c4568M : Machine 4 := unpackMachine4 1323399497
noncomputable def c4568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf337c3233c7cf13337cfc03c7c3000c303033f30f1
noncomputable def c4568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03fc0fcff8ffefff8cfef3fbff2cfc8ff2f0f83fe
noncomputable def c4568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4568tl c4568tr
noncomputable def c4568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4568t⟩
theorem c4568tl_closed : every (GhostNGram.checkLocal c4568M c4568S 1) c4568tl.values = true := by
  decide +kernel
theorem c4568tr_closed : every (GhostNGram.checkLocal c4568M c4568S 1) c4568tr.values = true := by
  decide +kernel
theorem c4568t_closed : every (GhostNGram.checkLocal c4568M c4568S 1) c4568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4568tl c4568tr (by decide +kernel) c4568tl_closed c4568tr_closed
noncomputable def c4568 : VerifiedNonhalting4 := ⟨c4568M,
  GhostNGram.check_neverHalts c4568M c4568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4568t_closed)⟩
noncomputable def c4569M : Machine 4 := unpackMachine4 1323439497
noncomputable def c4569tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0323c337f0cd3cfc7f0f10cfc7f3f1003c7c0f00c3f3f030000c3c030303c0f0f1
noncomputable def c4569tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc3ff30f3c03cfffeffff8330f03ff8f3fefcffbf0fefc0f8f0fe0cff83ffe
noncomputable def c4569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c4569tl c4569tr
noncomputable def c4569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c4569t⟩
theorem c4569tl_closed : every (GhostNGram.checkLocal c4569M c4569S 2) c4569tl.values = true := by
  decide +kernel
theorem c4569tr_closed : every (GhostNGram.checkLocal c4569M c4569S 2) c4569tr.values = true := by
  decide +kernel
theorem c4569t_closed : every (GhostNGram.checkLocal c4569M c4569S 2) c4569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c4569tl c4569tr (by decide +kernel) c4569tl_closed c4569tr_closed
noncomputable def c4569 : VerifiedNonhalting4 := ⟨c4569M,
  GhostNGram.check_neverHalts c4569M c4569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4569t_closed)⟩
noncomputable def c4570M : Machine 4 := unpackMachine4 1323463497
noncomputable def c4570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4cf1f3c7c3d33f3c3100c3030f0c00f1
noncomputable def c4570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0ff8ffefff8cfef0c83f2f0fbcfe
noncomputable def c4570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c4570tl c4570tr
noncomputable def c4570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4570t⟩
theorem c4570tl_closed : every (GhostNGram.checkLocal c4570M c4570S 1) c4570tl.values = true := by
  decide +kernel
theorem c4570tr_closed : every (GhostNGram.checkLocal c4570M c4570S 1) c4570tr.values = true := by
  decide +kernel
theorem c4570t_closed : every (GhostNGram.checkLocal c4570M c4570S 1) c4570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c4570tl c4570tr (by decide +kernel) c4570tl_closed c4570tr_closed
noncomputable def c4570 : VerifiedNonhalting4 := ⟨c4570M,
  GhostNGram.check_neverHalts c4570M c4570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4570t_closed)⟩
noncomputable def c4571M : Machine 4 := unpackMachine4 1323471497
noncomputable def c4571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd33c7cf133f4cfc00c3030f0c00f1
noncomputable def c4571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cffefffbcfe0fcbc3e33f83fe
noncomputable def c4571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4571tl c4571tr
noncomputable def c4571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4571t⟩
theorem c4571tl_closed : every (GhostNGram.checkLocal c4571M c4571S 1) c4571tl.values = true := by
  decide +kernel
theorem c4571tr_closed : every (GhostNGram.checkLocal c4571M c4571S 1) c4571tr.values = true := by
  decide +kernel
theorem c4571t_closed : every (GhostNGram.checkLocal c4571M c4571S 1) c4571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4571tl c4571tr (by decide +kernel) c4571tl_closed c4571tr_closed
noncomputable def c4571 : VerifiedNonhalting4 := ⟨c4571M,
  GhostNGram.check_neverHalts c4571M c4571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4571t_closed)⟩
noncomputable def c4572M : Machine 4 := unpackMachine4 1323479497
noncomputable def c4572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd33c7cf133f4cfc00c3030f0c00f1
noncomputable def c4572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cffefffbcfe0fcbc3e33f83fe
noncomputable def c4572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4572tl c4572tr
noncomputable def c4572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4572t⟩
theorem c4572tl_closed : every (GhostNGram.checkLocal c4572M c4572S 1) c4572tl.values = true := by
  decide +kernel
theorem c4572tr_closed : every (GhostNGram.checkLocal c4572M c4572S 1) c4572tr.values = true := by
  decide +kernel
theorem c4572t_closed : every (GhostNGram.checkLocal c4572M c4572S 1) c4572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4572tl c4572tr (by decide +kernel) c4572tl_closed c4572tr_closed
noncomputable def c4572 : VerifiedNonhalting4 := ⟨c4572M,
  GhostNGram.check_neverHalts c4572M c4572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4572t_closed)⟩
noncomputable def c4573M : Machine 4 := unpackMachine4 1323511497
noncomputable def c4573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd33c7cf133f4cfc00c3030f0c00f1
noncomputable def c4573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cffefffbcfe0fcbc3e33f83fe
noncomputable def c4573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c4573tl c4573tr
noncomputable def c4573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4573t⟩
theorem c4573tl_closed : every (GhostNGram.checkLocal c4573M c4573S 1) c4573tl.values = true := by
  decide +kernel
theorem c4573tr_closed : every (GhostNGram.checkLocal c4573M c4573S 1) c4573tr.values = true := by
  decide +kernel
theorem c4573t_closed : every (GhostNGram.checkLocal c4573M c4573S 1) c4573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c4573tl c4573tr (by decide +kernel) c4573tl_closed c4573tr_closed
noncomputable def c4573 : VerifiedNonhalting4 := ⟨c4573M,
  GhostNGram.check_neverHalts c4573M c4573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4573t_closed)⟩
noncomputable def c4574M : Machine 4 := unpackMachine4 1323519497
noncomputable def c4574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f2f3f7c32f3c70f133c4cfdf3f30fc33f3c3000c303003f00f1
noncomputable def c4574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff03fffe303c3cfcffbcfe0ffbc3e3fcbff233f8ffe
noncomputable def c4574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c4574tl c4574tr
noncomputable def c4574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4574t⟩
theorem c4574tl_closed : every (GhostNGram.checkLocal c4574M c4574S 1) c4574tl.values = true := by
  decide +kernel
theorem c4574tr_closed : every (GhostNGram.checkLocal c4574M c4574S 1) c4574tr.values = true := by
  decide +kernel
theorem c4574t_closed : every (GhostNGram.checkLocal c4574M c4574S 1) c4574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c4574tl c4574tr (by decide +kernel) c4574tl_closed c4574tr_closed
noncomputable def c4574 : VerifiedNonhalting4 := ⟨c4574M,
  GhostNGram.check_neverHalts c4574M c4574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4574t_closed)⟩
noncomputable def c4575M : Machine 4 := unpackMachine4 1454567497
noncomputable def c4575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3c8cf103c70f1f3c4cfcf3f303c00c3030f0f3031
noncomputable def c4575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf300fc03f03f3fe3ffbff2cfc8ff20ffbffe
noncomputable def c4575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4575tl c4575tr
noncomputable def c4575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4575t⟩
theorem c4575tl_closed : every (GhostNGram.checkLocal c4575M c4575S 1) c4575tl.values = true := by
  decide +kernel
theorem c4575tr_closed : every (GhostNGram.checkLocal c4575M c4575S 1) c4575tr.values = true := by
  decide +kernel
theorem c4575t_closed : every (GhostNGram.checkLocal c4575M c4575S 1) c4575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4575tl c4575tr (by decide +kernel) c4575tl_closed c4575tr_closed
noncomputable def c4575 : VerifiedNonhalting4 := ⟨c4575M,
  GhostNGram.check_neverHalts c4575M c4575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4575t_closed)⟩
noncomputable def c4576M : Machine 4 := unpackMachine4 2094567497
noncomputable def c4576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f2c3c4cf1f3c7cfcf0c703c00c303033f00f1
noncomputable def c4576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fffe30cfc0f0ffb3feffc8cfef3f8ffe
noncomputable def c4576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c4576tl c4576tr
noncomputable def c4576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4576t⟩
theorem c4576tl_closed : every (GhostNGram.checkLocal c4576M c4576S 1) c4576tl.values = true := by
  decide +kernel
theorem c4576tr_closed : every (GhostNGram.checkLocal c4576M c4576S 1) c4576tr.values = true := by
  decide +kernel
theorem c4576t_closed : every (GhostNGram.checkLocal c4576M c4576S 1) c4576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c4576tl c4576tr (by decide +kernel) c4576tl_closed c4576tr_closed
noncomputable def c4576 : VerifiedNonhalting4 := ⟨c4576M,
  GhostNGram.check_neverHalts c4576M c4576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4576t_closed)⟩
noncomputable def c4577M : Machine 4 := unpackMachine4 1332975497
noncomputable def c4577tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x665f762504e8000e390000000328163183cbd3700060f2f4dc03183cbd37189a00038e463123cbef400000f2f99c03123cbef42915000018000000000600f150000180000e000e2500098f2fbd0
noncomputable def c4577tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x98079a3f031201e68fd8c48079a3f4d22000143c13a00797c601e2000143e748800050f000e01e5f1800065f764d00000194e093488003ca9631997dd8940788003ca99d22000f2a589a00797c6
noncomputable def c4577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53257139749) c4577tl c4577tr
noncomputable def c4577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf23cbc0018000), (unpackWindows 13 3 5 0x2746268004e748a69101e2c6300c6000c631206240038000), c4577t⟩
theorem c4577tl_closed : every (GhostNGram.checkLocal c4577M c4577S 2) c4577tl.values = true := by
  decide +kernel
theorem c4577tr_closed : every (GhostNGram.checkLocal c4577M c4577S 2) c4577tr.values = true := by
  decide +kernel
theorem c4577t_closed : every (GhostNGram.checkLocal c4577M c4577S 2) c4577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53257139749) c4577tl c4577tr (by decide +kernel) c4577tl_closed c4577tr_closed
noncomputable def c4577 : VerifiedNonhalting4 := ⟨c4577M,
  GhostNGram.check_neverHalts c4577M c4577S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4577t_closed)⟩
noncomputable def c4578M : Machine 4 := unpackMachine4 1332991497
noncomputable def c4578tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x75e99b03c55d7a66c0f154fafba43c543ebee931150fafba4c4553ebee90003bd3389400003ebea73115000018000000000600f150000180000e000e2500004fafa9c
noncomputable def c4578tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b888003ea9be22000faa40003d3328155f0f4ce3d0000000328101e2000faa415c00038f455f0000e3d000acfafde0002a3ebf7822ab8fafde08aaf3ebf78015c3d338f4
noncomputable def c4578tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3373015144880) c4578tll c4578tlr
noncomputable def c4578trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x15c267d7c655f099f5f1957c007d7c6000e01f5f1815c007d7c6000e99f5f1b11575fb65d00000194e0800075fb655ae22f4cfaa6f88bd33ea93c55d7ed9740002665382
noncomputable def c4578trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2b88f5e954fbe23d7a553e2aba67dc3f8aae01f70fc00aa67dc3f01e3d7a553eb88800050fbe22000143e2a64faf4ee8a983ebd3b80064faf4ee01e2000143c00a807dc3f
noncomputable def c4578tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1627059438) c4578trl c4578trr
noncomputable def c4578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32410648233) c4578tl c4578tr
noncomputable def c4578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x4cfa01f5e99cfaf1f5fd7a40018000), (unpackWindows 11 3 5 0xabe015c4557002b7c46b8880f1c45478a80038000), c4578t⟩
theorem c4578tll_closed : every (GhostNGram.checkLocal c4578M c4578S 2) c4578tll.values = true := by
  decide +kernel
theorem c4578tlr_closed : every (GhostNGram.checkLocal c4578M c4578S 2) c4578tlr.values = true := by
  decide +kernel
theorem c4578tl_closed : every (GhostNGram.checkLocal c4578M c4578S 2) c4578tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3373015144880) c4578tll c4578tlr (by decide +kernel) c4578tll_closed c4578tlr_closed
theorem c4578trl_closed : every (GhostNGram.checkLocal c4578M c4578S 2) c4578trl.values = true := by
  decide +kernel
theorem c4578trr_closed : every (GhostNGram.checkLocal c4578M c4578S 2) c4578trr.values = true := by
  decide +kernel
theorem c4578tr_closed : every (GhostNGram.checkLocal c4578M c4578S 2) c4578tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1627059438) c4578trl c4578trr (by decide +kernel) c4578trl_closed c4578trr_closed
theorem c4578t_closed : every (GhostNGram.checkLocal c4578M c4578S 2) c4578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32410648233) c4578tl c4578tr (by decide +kernel) c4578tl_closed c4578tr_closed
noncomputable def c4578 : VerifiedNonhalting4 := ⟨c4578M,
  GhostNGram.check_neverHalts c4578M c4578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4578t_closed)⟩
noncomputable def c4579M : Machine 4 := unpackMachine4 1333031497
noncomputable def c4579tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3281000118c68740098f6dcd8000f98c6340003b7318d004ec000dfb00000f6d99c000fb6e62a2cf4000018000000000600ef40000180000e000de50003c6318d0
noncomputable def c4579tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2767800040f002601eecdc13b007b6be000198d0e08003807b6be01de000103c00000653820000dca8e0a7678003da10000dcc68740778003da10001b6e55340004634382
noncomputable def c4579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107158045) c4579tl c4579tr
noncomputable def c4579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xf7b6e5b98e6318c623db40018000), (unpackWindows 6 3 5 0x13b00139d9e03bc0038000), c4579t⟩
theorem c4579tl_closed : every (GhostNGram.checkLocal c4579M c4579S 2) c4579tl.values = true := by
  decide +kernel
theorem c4579tr_closed : every (GhostNGram.checkLocal c4579M c4579S 2) c4579tr.values = true := by
  decide +kernel
theorem c4579t_closed : every (GhostNGram.checkLocal c4579M c4579S 2) c4579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107158045) c4579tl c4579tr (by decide +kernel) c4579tl_closed c4579tr_closed
noncomputable def c4579 : VerifiedNonhalting4 := ⟨c4579M,
  GhostNGram.check_neverHalts c4579M c4579S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4579t_closed)⟩
noncomputable def c4580M : Machine 4 := unpackMachine4 1333055497
noncomputable def c4580tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x6e5f76a504e8000e39000000032816b5a3cbd3700068f2f4dc035a3cbd371a9a00038e46b523cbef400000f2f99c03523cbef42915000018000000000600f150000180000e000e2500098f2fbd0
noncomputable def c4580tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x98079a3f035201e68fdad48079a3f4d22000143c13a00797c601e2000143e748800050f000e01e5f1800065f76cd00000194e093488003ca96b5b97dda940788003ca99d22000f2a5a9a00797c6
noncomputable def c4580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57686324901) c4580tl c4580tr
noncomputable def c4580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf23cbc0018000), (unpackWindows 13 3 5 0x2746a68004e748a69101e2d6b40d6800d6b5206a40038000), c4580t⟩
theorem c4580tl_closed : every (GhostNGram.checkLocal c4580M c4580S 2) c4580tl.values = true := by
  decide +kernel
theorem c4580tr_closed : every (GhostNGram.checkLocal c4580M c4580S 2) c4580tr.values = true := by
  decide +kernel
theorem c4580t_closed : every (GhostNGram.checkLocal c4580M c4580S 2) c4580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57686324901) c4580tl c4580tr (by decide +kernel) c4580tl_closed c4580tr_closed
noncomputable def c4580 : VerifiedNonhalting4 := ⟨c4580M,
  GhostNGram.check_neverHalts c4580M c4580S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4580t_closed)⟩
noncomputable def c4581M : Machine 4 := unpackMachine4 1333103497
noncomputable def c4581tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2addbf360f190f6f4e48c923dbf36000a8f6fcd88c92ddbf360003bf2d89400003dbea72d15000018000000000600f150000180000e000e250000376fa9c
noncomputable def c4581tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d196df96a501e2000f6a400000032810000fcb4a04f196df96a5056c000e3b249b3f2d8ec3c64ddbd392d19376f4e4926c000e3b015b3f2d8ec
noncomputable def c4581tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3099103524068) c4581tll c4581tlr
noncomputable def c4581trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15b007b7c6000f96edf1800065a5382000e01edf1a49b007b7c6ada2fcb77240006df96d5ada2000f6a4078bf2ddc94da2fcb77240000065382
noncomputable def c4581trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2324e5bbb3f002b96eecfeb68edf99378c9201eecfc00a807bb3fada2000143c078edf9937056d96edf18078800050f4da2000143d368edf9937
noncomputable def c4581tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2515615332294) c4581trl c4581trr
noncomputable def c4581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1333721578921) c4581tl c4581tr
noncomputable def c4581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcb7601ef6fcb76f1edefcb40018000), (unpackWindows 11 3 5 0xada49b0015b46478cab68a6d101e319240038000), c4581t⟩
theorem c4581tll_closed : every (GhostNGram.checkLocal c4581M c4581S 2) c4581tll.values = true := by
  decide +kernel
theorem c4581tlr_closed : every (GhostNGram.checkLocal c4581M c4581S 2) c4581tlr.values = true := by
  decide +kernel
theorem c4581tl_closed : every (GhostNGram.checkLocal c4581M c4581S 2) c4581tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3099103524068) c4581tll c4581tlr (by decide +kernel) c4581tll_closed c4581tlr_closed
theorem c4581trl_closed : every (GhostNGram.checkLocal c4581M c4581S 2) c4581trl.values = true := by
  decide +kernel
theorem c4581trr_closed : every (GhostNGram.checkLocal c4581M c4581S 2) c4581trr.values = true := by
  decide +kernel
theorem c4581tr_closed : every (GhostNGram.checkLocal c4581M c4581S 2) c4581tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2515615332294) c4581trl c4581trr (by decide +kernel) c4581trl_closed c4581trr_closed
theorem c4581t_closed : every (GhostNGram.checkLocal c4581M c4581S 2) c4581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1333721578921) c4581tl c4581tr (by decide +kernel) c4581tl_closed c4581tr_closed
noncomputable def c4581 : VerifiedNonhalting4 := ⟨c4581M,
  GhostNGram.check_neverHalts c4581M c4581S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4581t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
