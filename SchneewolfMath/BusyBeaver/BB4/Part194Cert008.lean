import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part194
noncomputable def c735M : Machine 4 := unpackMachine4 4245159217
noncomputable def c735tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x328100000dc6832813b14700000281bb157000087b0eb157000087b05495900000281bb152000b4da8eb152000b4da8000ec000b4da8000000000018000000a6e341803b152000b4da83b157000087b0
noncomputable def c735tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0x6758a0169b8c901d8a0010f95d6759d0169b64501d8a0169b8c955d8a0169b8c93b1570169b64501d9d0169b64500007dc683615eb157000006150000700003615000070169b8b155d9d0169b645
noncomputable def c735tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3291211964089877) c735tll c735tlr
noncomputable def c735trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xeb3ac2d371eaa55d8a00005bd23b3ac2d371eaa000ec2d371eaa62aec2d371eaabb3ac2d371eaa01d8a00005a1e000002d371a1e00000000653826758a0010f95d01d8a00000382000008d06538262a4a00000ca2
noncomputable def c735trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 12 0xbb3ac000b456feb3ac000b456feb1520000853f62aec000b456f3b3ac000b456f000eca6e3450f3b1520000853f62aec0000040301d8a2d371bd262a4a00005a66000ec0000050fbb1520000853f
noncomputable def c735tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1818085426224082) c735trl c735trr
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1510222171535709) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 5 0x169ba6e34000b42d3710000800005dc6830000300000), (unpackWindows 20 4 5 0x6759d55d9d01d9deb157bb1573b157eb152bb1523b152eb3acbb3ac3b3ac62aec000ec62a4a6758a55d8a01d8a0000700000), c735t⟩
theorem c735tll_closed : every (GhostNGram.checkLocal c735M c735S 3) c735tll.values = true := by
  decide +kernel
theorem c735tlr_closed : every (GhostNGram.checkLocal c735M c735S 3) c735tlr.values = true := by
  decide +kernel
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 3) c735tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3291211964089877) c735tll c735tlr (by decide +kernel) c735tll_closed c735tlr_closed
theorem c735trl_closed : every (GhostNGram.checkLocal c735M c735S 3) c735trl.values = true := by
  decide +kernel
theorem c735trr_closed : every (GhostNGram.checkLocal c735M c735S 3) c735trr.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 3) c735tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1818085426224082) c735trl c735trr (by decide +kernel) c735trl_closed c735trr_closed
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 3) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1510222171535709) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 4309159217
noncomputable def c736tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf80ca058a98000615628e0000a040765df0ba854d977c2ea0000000328101d947c2ea007621f0ba854d887c2ea007600b0ba8000000006000005df018054d802c2ea153651f0ba8
noncomputable def c736tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xec5000038200000194e098a9961763d62a600218f58a9801463d62a6f85d8f58a996177b1000ef85dec58a980147b1000ef80d8558a980087b1000e585dec58a9be177b1
noncomputable def c736tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939537941) c736tll c736tlr
noncomputable def c736trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26c5010f84e3b140a3e13a6c542ef9c29b140a3e708ec542ef9c23b14043e138ec5010f9c29b14043e70800042ef81e3b14001607a6c5000581e9b140016708ec5028f9c2
noncomputable def c736trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x153651f055f54d977c157d53600b055f54d8000288d5360000a5354d887c157c07621f050f01d947c143d53600004033b150bbe13a6c542ef84e01d8000143c0765df050f
noncomputable def c736tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2664224585806) c736trl c736trr
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67523458) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0xf85cb0b8014bbe147c10f800b085de0a3c0878008000af80c0018000), (unpackWindows 7 3 5 0xc54d53600ec9b1476280038000), c736t⟩
theorem c736tll_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tll.values = true := by
  decide +kernel
theorem c736tlr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tlr.values = true := by
  decide +kernel
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939537941) c736tll c736tlr (by decide +kernel) c736tll_closed c736tlr_closed
theorem c736trl_closed : every (GhostNGram.checkLocal c736M c736S 2) c736trl.values = true := by
  decide +kernel
theorem c736trr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736trr.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2664224585806) c736trl c736trr (by decide +kernel) c736trl_closed c736trr_closed
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 2) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67523458) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 4437159217
noncomputable def c737tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x730a1c00000050145130a0006d47d61944c28001b51f5829930a0006d47d6001cc28001b51f580000000000000c0000000147cf503000001cc0001547ca0744c28001b51f58
noncomputable def c737tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x114513006d47e1290001cc01b51f84a401d13006d47e1291d144c01b51f84a400001df3d40cc150000007cf5031405930a64000000c150000070000033054c29674000001b21
noncomputable def c737tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 50433) c737tlll c737tllr
noncomputable def c737tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x114514406d47cc850001d101b51f321401d14406d47cc851d145101b51f3214730a6401547cc3d29944c01b51f84a4c2993006d47e12900000700551f3cc5130a64000000c6d
noncomputable def c737tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x76d47e144c801cc2800001541e0000001547cf507800000000031470229945101b51f3214c2994406d47cc8500730a0000001c08000000f50314702
noncomputable def c737tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1820883891285118085) c737tlrl c737tlrr
noncomputable def c737tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1820882516895588649) c737tll c737tlr
noncomputable def c737trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x1930a65b51f8513230a6516d47e144c8730a65b51f8513244c2996d47e144c9945145b51f851320074516d47e144c8745145b51f851324514516d47e144c8a65145b51f85132
noncomputable def c737trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x1cc29600001b51d9144c2800006d95265130a00001b654801cc28551f3d95244c2960000087529930a58000021d4a29930a0000056548744c2800006d952
noncomputable def c737trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 518095926322142538) c737trll c737trlr
noncomputable def c737trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 9 0x744c2800084966744c29900000848cd930a6400002123300730a000212599c00073147cf50a0f64c29600001b51d8c299300000008030001cc000000283c730a64000021233
noncomputable def c737trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x29944c0006d429fd145130001b50a7f65144c0006d429fc01d130001b50a7f65130a000212599ca64c2800084966730a64c00015429fc745130001b50a7f
noncomputable def c737trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1244333252081391207) c737trrl c737trrr
noncomputable def c737tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1238671866701730934) c737trl c737trr
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 127935566074162) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 6 0x1b51f00551f00001b0006d451f3d40001541547cf0000080000057cf503000003000000), (unpackWindows 27 4 6 0x64c29944c2991cc29964c29644c2961cc29630a6512994516514514514511d14510074510001d130a64c29944c65144c45144c1d144c00744c0001cc29930a65130a45130a1d130a00730a000007000000), c737t⟩
theorem c737tlll_closed : every (GhostNGram.checkLocal c737M c737S 3) c737tlll.values = true := by
  decide +kernel
theorem c737tllr_closed : every (GhostNGram.checkLocal c737M c737S 3) c737tllr.values = true := by
  decide +kernel
theorem c737tll_closed : every (GhostNGram.checkLocal c737M c737S 3) c737tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 50433) c737tlll c737tllr (by decide +kernel) c737tlll_closed c737tllr_closed
theorem c737tlrl_closed : every (GhostNGram.checkLocal c737M c737S 3) c737tlrl.values = true := by
  decide +kernel
theorem c737tlrr_closed : every (GhostNGram.checkLocal c737M c737S 3) c737tlrr.values = true := by
  decide +kernel
theorem c737tlr_closed : every (GhostNGram.checkLocal c737M c737S 3) c737tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1820883891285118085) c737tlrl c737tlrr (by decide +kernel) c737tlrl_closed c737tlrr_closed
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 3) c737tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1820882516895588649) c737tll c737tlr (by decide +kernel) c737tll_closed c737tlr_closed
theorem c737trll_closed : every (GhostNGram.checkLocal c737M c737S 3) c737trll.values = true := by
  decide +kernel
theorem c737trlr_closed : every (GhostNGram.checkLocal c737M c737S 3) c737trlr.values = true := by
  decide +kernel
theorem c737trl_closed : every (GhostNGram.checkLocal c737M c737S 3) c737trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 518095926322142538) c737trll c737trlr (by decide +kernel) c737trll_closed c737trlr_closed
theorem c737trrl_closed : every (GhostNGram.checkLocal c737M c737S 3) c737trrl.values = true := by
  decide +kernel
theorem c737trrr_closed : every (GhostNGram.checkLocal c737M c737S 3) c737trrr.values = true := by
  decide +kernel
theorem c737trr_closed : every (GhostNGram.checkLocal c737M c737S 3) c737trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1244333252081391207) c737trrl c737trrr (by decide +kernel) c737trrl_closed c737trrr_closed
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 3) c737tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1238671866701730934) c737trl c737trr (by decide +kernel) c737trl_closed c737trr_closed
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 3) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 127935566074162) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 4565159217
noncomputable def c738tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xcbe432813b1470000028165947000002810000000003281000ec000b2ca80000000000180555890000018000000965f218055596000b2ca8
noncomputable def c738tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x62aac016597d962ab10165963d3b1550165963d62aac00003b25ab15500000615000070000361500007cbe4361500007016597b1
noncomputable def c738tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2446778444023317) c738tll c738tlr
noncomputable def c738trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xab1552cb2f8b2000002cb2f91e3b1552cb2f8b28b1552cb2f8b201d8a0000591eab2ca000003820000000065382000007c865382ab2ca0000591e
noncomputable def c738trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x62aac000b2567000ec965f250f5562c000b2567000ec0000050f5558a00005aca01d8a2cb2faca62aac00000483555960000050f
noncomputable def c738tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3031946263288522) c738trl c738trr
noncomputable def c738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32478542693250) c738tl c738tr
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0x1659965f2000b22cb2f00005cbe430000300000), (unpackWindows 14 4 5 0x55596ab1558b1553b15562ab162aac5562c000ecab2ca5558aac58a01d8a0000700000), c738t⟩
theorem c738tll_closed : every (GhostNGram.checkLocal c738M c738S 3) c738tll.values = true := by
  decide +kernel
theorem c738tlr_closed : every (GhostNGram.checkLocal c738M c738S 3) c738tlr.values = true := by
  decide +kernel
theorem c738tl_closed : every (GhostNGram.checkLocal c738M c738S 3) c738tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2446778444023317) c738tll c738tlr (by decide +kernel) c738tll_closed c738tlr_closed
theorem c738trl_closed : every (GhostNGram.checkLocal c738M c738S 3) c738trl.values = true := by
  decide +kernel
theorem c738trr_closed : every (GhostNGram.checkLocal c738M c738S 3) c738trr.values = true := by
  decide +kernel
theorem c738tr_closed : every (GhostNGram.checkLocal c738M c738S 3) c738tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3031946263288522) c738trl c738trr (by decide +kernel) c738trl_closed c738trr_closed
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 3) c738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32478542693250) c738tl c738tr (by decide +kernel) c738tl_closed c738tr_closed
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 4629159217
noncomputable def c739tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x328154957000b87b03b1470000028155d89000002813b157000b87b0000000000018000000a6e34180000ec000b4da8bb157000b87b0
noncomputable def c739tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x62a4a0170f95d3b1570169b64501d8a0170f95d55d8a0170f95d00007dc683615bb1570000061554957000006150000700003615000070169b8b1
noncomputable def c739tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3697816193) c739tll c739tlr
noncomputable def c739trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x1d8a2d371bd262aec00005c2692aec00005c2655d8a00005bd201d8a00005a1e01d8a000003820000000065382000008d065382000002d371a1e
noncomputable def c739trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x62aec000b456f3b152000b853fbb152000b853f54952000b853f000ec0000050f92a4a00005be262aec0000048392aec00000483000eca6e3450f
noncomputable def c739tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1735347176233954) c739trl c739trr
noncomputable def c739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2579772130523485) c739tl c739tr
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 5 0x169b000b8a6e34000b42d37100005dc6830000300000), (unpackWindows 15 4 5 0x54957bb1573b15754952bb1523b15292aec62aec000ec92a4a62a4a55d8a01d8a0000700000), c739t⟩
theorem c739tll_closed : every (GhostNGram.checkLocal c739M c739S 3) c739tll.values = true := by
  decide +kernel
theorem c739tlr_closed : every (GhostNGram.checkLocal c739M c739S 3) c739tlr.values = true := by
  decide +kernel
theorem c739tl_closed : every (GhostNGram.checkLocal c739M c739S 3) c739tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3697816193) c739tll c739tlr (by decide +kernel) c739tll_closed c739tlr_closed
theorem c739trl_closed : every (GhostNGram.checkLocal c739M c739S 3) c739trl.values = true := by
  decide +kernel
theorem c739trr_closed : every (GhostNGram.checkLocal c739M c739S 3) c739trr.values = true := by
  decide +kernel
theorem c739tr_closed : every (GhostNGram.checkLocal c739M c739S 3) c739tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1735347176233954) c739trl c739trr (by decide +kernel) c739trl_closed c739trr_closed
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 3) c739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2579772130523485) c739tl c739tr (by decide +kernel) c739tl_closed c739tr_closed
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 4757159217
noncomputable def c740tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3e0328154d957c2aa18a380002810000000ca0553600b0aa80000000060000055f018001d802c2aa007655f0aa8
noncomputable def c740tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x62a6f8558f58a9be157b162a658558f58a996157b1000e000d854003be03615000e5855ec4003be157b1
noncomputable def c740tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1694767253013) c740tll c740tlr
noncomputable def c740trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xec542af84e9b140016708ec542af9c29b150abe70a6c5000581e00000194e0800040653823b14001607800042af81e
noncomputable def c740trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x54d957c155c07655f050f54d802c155d53600004834a52000120d89480004839b12000120c076000050f
noncomputable def c740tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2664291825742) c740trl c740trr
noncomputable def c740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1014954460034) c740tl c740tr
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x3e152c2b57c005842af000af80c0018000), (unpackWindows 10 3 5 0x18a9aa6c01d93628ec54d89625294a40038000), c740t⟩
theorem c740tll_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tll.values = true := by
  decide +kernel
theorem c740tlr_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tlr.values = true := by
  decide +kernel
theorem c740tl_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1694767253013) c740tll c740tlr (by decide +kernel) c740tll_closed c740tlr_closed
theorem c740trl_closed : every (GhostNGram.checkLocal c740M c740S 2) c740trl.values = true := by
  decide +kernel
theorem c740trr_closed : every (GhostNGram.checkLocal c740M c740S 2) c740trr.values = true := by
  decide +kernel
theorem c740tr_closed : every (GhostNGram.checkLocal c740M c740S 2) c740tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2664291825742) c740trl c740trr (by decide +kernel) c740trl_closed c740trr_closed
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 2) c740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1014954460034) c740tl c740tr (by decide +kernel) c740tl_closed c740tr_closed
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 4885159217
noncomputable def c741tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0xbb157000097b03b15200018da8bb15200018da83b157000097b03b3ac000b4da8000000000018000000a6e34180000ec000b4da8bb3ac000b4da8
noncomputable def c741tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xdc683281eb15700000281000000000328154957a6e347b03b157a6e347b0bb157a6e347b004957a6e347b03b14700000281
noncomputable def c741tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32864683952) c741tlll c741tllr
noncomputable def c741tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x49570169b64555d9d0169b8b13b1570169b645000070169b8b1000070000361500007dc68361500000dc68f91d01d9d0169b8b1
noncomputable def c741tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x55d8adc68f95d55d8a0012f95d01d8adc68f95d55d8a0031b8c901d9d0031b64555d9d0031b64501d8a0031b8c901d8a0012f95d
noncomputable def c741tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1488012918240837) c741tlrl c741tlrr
noncomputable def c741tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3291211964089877) c741tll c741tlr
noncomputable def c741trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x62a4a00000c2601d8a00005a1e000002d371a1e000000006538262a4adc68f95d92a4adc68f95d01d8a00000382000008d065382
noncomputable def c741trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x6758a00005a5e62a4a2d371bd292a4a2d371bd201d8a2d371bd262aec06371eaa92aec06371eaa55d8a00005bd20024a2d371bd2
noncomputable def c741trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1013716557482) c741trll c741trlr
noncomputable def c741trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xbb1520000953f000eca6e3450f3b1520000953f62aec00000483000ec2d371a7662aec2d371a7692aec2d371a76000ec0000050f
noncomputable def c741trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xbb3ac0001856f92aec000b456f3b3ac0001856f54952a6e3453f3b152a6e3453fbb152a6e3453f04952a6e3453f62aec000b456f
noncomputable def c741trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 80109323583) c741trrl c741trrr
noncomputable def c741tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1818085426203618) c741trl c741trr
noncomputable def c741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2520548702557) c741tl c741tr
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 4 5 0x31b0169b00018a6e34000b42d3710000900005dc6830000300000), (unpackWindows 24 4 5 0x55d9d01d9d5495704957bb1573b1575495204952bb1523b15200012bb3ac3b3ac92aec62aec000ec92a4a62a4a0024a6758a55d8a01d8a0000700000), c741t⟩
theorem c741tlll_closed : every (GhostNGram.checkLocal c741M c741S 3) c741tlll.values = true := by
  decide +kernel
theorem c741tllr_closed : every (GhostNGram.checkLocal c741M c741S 3) c741tllr.values = true := by
  decide +kernel
theorem c741tll_closed : every (GhostNGram.checkLocal c741M c741S 3) c741tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32864683952) c741tlll c741tllr (by decide +kernel) c741tlll_closed c741tllr_closed
theorem c741tlrl_closed : every (GhostNGram.checkLocal c741M c741S 3) c741tlrl.values = true := by
  decide +kernel
theorem c741tlrr_closed : every (GhostNGram.checkLocal c741M c741S 3) c741tlrr.values = true := by
  decide +kernel
theorem c741tlr_closed : every (GhostNGram.checkLocal c741M c741S 3) c741tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1488012918240837) c741tlrl c741tlrr (by decide +kernel) c741tlrl_closed c741tlrr_closed
theorem c741tl_closed : every (GhostNGram.checkLocal c741M c741S 3) c741tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3291211964089877) c741tll c741tlr (by decide +kernel) c741tll_closed c741tlr_closed
theorem c741trll_closed : every (GhostNGram.checkLocal c741M c741S 3) c741trll.values = true := by
  decide +kernel
theorem c741trlr_closed : every (GhostNGram.checkLocal c741M c741S 3) c741trlr.values = true := by
  decide +kernel
theorem c741trl_closed : every (GhostNGram.checkLocal c741M c741S 3) c741trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1013716557482) c741trll c741trlr (by decide +kernel) c741trll_closed c741trlr_closed
theorem c741trrl_closed : every (GhostNGram.checkLocal c741M c741S 3) c741trrl.values = true := by
  decide +kernel
theorem c741trrr_closed : every (GhostNGram.checkLocal c741M c741S 3) c741trrr.values = true := by
  decide +kernel
theorem c741trr_closed : every (GhostNGram.checkLocal c741M c741S 3) c741trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 80109323583) c741trrl c741trrr (by decide +kernel) c741trrl_closed c741trrr_closed
theorem c741tr_closed : every (GhostNGram.checkLocal c741M c741S 3) c741tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1818085426203618) c741trl c741trr (by decide +kernel) c741trl_closed c741trr_closed
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 3) c741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2520548702557) c741tl c741tr (by decide +kernel) c741tl_closed c741tr_closed
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 4949159217
noncomputable def c742tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x650e0000a04000000328154d977c2ea153600b0bd0628e0000a0407625f0ba854d897c2ea007600b0ba8000000006000005df018054d802c2ea00765df0ba8
noncomputable def c742tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x18a9961763d62a6f85d8f4003be177b162a6f85dec58a9800963d62a60025ec400396177b162a600018540038003615000ef80d8558a996177b1
noncomputable def c742tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65024641) c742tll c742tlr
noncomputable def c742trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b150bbe70a6c542ef9c29b140016708ec5012f9c29b1404be70a6c5000581e9b28001607800040653829b280000e0800000653823b14001607800042ef81e
noncomputable def c742trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x153625f055f54d977c157c0765df050f54d8000289d53600b055f54d8000120c076000050f9b1404be138ec542ef84e9b150bbe13807625f050f
noncomputable def c742tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1014955702350) c742trl c742trr
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1014954460034) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x7c2e585eef825f001610bbc0978009000af80c0018000), (unpackWindows 8 3 5 0x9b28c54d53600ec9b1476280038000), c742t⟩
theorem c742tll_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tll.values = true := by
  decide +kernel
theorem c742tlr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tlr.values = true := by
  decide +kernel
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65024641) c742tll c742tlr (by decide +kernel) c742tll_closed c742tlr_closed
theorem c742trl_closed : every (GhostNGram.checkLocal c742M c742S 2) c742trl.values = true := by
  decide +kernel
theorem c742trr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742trr.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 2) c742tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1014955702350) c742trl c742trr (by decide +kernel) c742trl_closed c742trr_closed
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 2) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1014954460034) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 5013159217
noncomputable def c743tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x62aa00018558a380002810000000ca040003e43281555802cb2a007665f2ca80000000060000065f218001d802cb2a155665f2ca8
noncomputable def c743tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x62aaf9658f4003be597b162aaf965ec58aa965963d55620002c9400396597b1000ef90d8563188000b25ac620002c958aa96597b1
noncomputable def c743tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939537941) c743tll c743tlr
noncomputable def c743trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b152cbe55aac50005aca3b152cbeb2aac54b2facaab1400164780004b2f91e00000194e0800048653823b1400164798aa80098b2
noncomputable def c743trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x555997c959c076000050f01d997c943d55600b25675558000120e31b00004838c62002636ab1880098da5562002636ab1b0000483
noncomputable def c743tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2939178645846) c743trl c743trr
noncomputable def c743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1014954460034) c743tl c743tr
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x3e592cb397c80594b2f000af90c0018000), (unpackWindows 10 3 5 0x18aaaab1ac6318c555600ecab1476280038000), c743t⟩
theorem c743tll_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tll.values = true := by
  decide +kernel
theorem c743tlr_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tlr.values = true := by
  decide +kernel
theorem c743tl_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939537941) c743tll c743tlr (by decide +kernel) c743tll_closed c743tlr_closed
theorem c743trl_closed : every (GhostNGram.checkLocal c743M c743S 2) c743trl.values = true := by
  decide +kernel
theorem c743trr_closed : every (GhostNGram.checkLocal c743M c743S 2) c743trr.values = true := by
  decide +kernel
theorem c743tr_closed : every (GhostNGram.checkLocal c743M c743S 2) c743tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2939178645846) c743trl c743trr (by decide +kernel) c743trl_closed c743trr_closed
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 2) c743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1014954460034) c743tl c743tr (by decide +kernel) c743tl_closed c743tr_closed
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part194
