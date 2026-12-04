import SchneewolfMath.BusyBeaver.BB4.Part064Join000
import SchneewolfMath.BusyBeaver.BB4.Part064Join001
import SchneewolfMath.BusyBeaver.BB4.Part064Join002
import SchneewolfMath.BusyBeaver.BB4.Part064Tree000
import SchneewolfMath.BusyBeaver.BB4.Part064Tree001
import SchneewolfMath.BusyBeaver.BB4.Part064Tree002
import SchneewolfMath.BusyBeaver.BB4.Part064Tree003
import SchneewolfMath.BusyBeaver.BB4.Part064Tree004
import SchneewolfMath.BusyBeaver.BB4.Part064Tree005
import SchneewolfMath.BusyBeaver.BB4.Part064Tree006
import SchneewolfMath.BusyBeaver.BB4.Part064Tree007
import SchneewolfMath.BusyBeaver.BB4.Part064Tree008
import SchneewolfMath.BusyBeaver.BB4.Part064Tree009
import SchneewolfMath.BusyBeaver.BB4.Part064Tree010
import SchneewolfMath.BusyBeaver.BB4.Part064Tree011
import SchneewolfMath.BusyBeaver.BB4.Part064Tree012
import SchneewolfMath.BusyBeaver.BB4.Part064Tree013
import SchneewolfMath.BusyBeaver.BB4.Part064Tree015
import SchneewolfMath.BusyBeaver.BB4.Part064Tree017
import SchneewolfMath.BusyBeaver.BB4.Part064Tree018
import SchneewolfMath.BusyBeaver.BB4.Part064Tree019
import SchneewolfMath.BusyBeaver.BB4.Part064Tree021
import SchneewolfMath.BusyBeaver.BB4.Part064Tree024
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part064
noncomputable def p1 : PartialMachine 4 := unpackPartial4 11869523
noncomputable def d1 : SubtreeDB4 := (.node 11869775 ⟨3,3,false,p106,b106⟩ (.node 11869670 ⟨3,3,false,p54,b54⟩ (.node 11869607 ⟨3,3,false,p4,b4⟩ (.node 11869586 ⟨3,3,false,p3,b3⟩ (.node 11869565 ⟨3,3,false,p2,b2⟩ .empty .empty) .empty) (.node 11869628 ⟨3,4,false,p5,b5⟩ .empty .empty)) (.node 11869712 ⟨3,3,false,p56,b56⟩ (.node 11869691 ⟨3,3,false,p55,b55⟩ .empty .empty) (.node 11869733 ⟨3,4,false,p57,b57⟩ .empty .empty))) (.node 11869880 ⟨3,3,false,p318,b318⟩ (.node 11869817 ⟨3,3,false,p188,b188⟩ (.node 11869796 ⟨3,3,false,p187,b187⟩ .empty .empty) (.node 11869838 ⟨3,4,false,p189,b189⟩ .empty .empty)) (.node 11869922 ⟨3,3,false,p320,b320⟩ (.node 11869901 ⟨3,3,false,p319,b319⟩ .empty .empty) (.node 11869943 ⟨3,4,false,p321,b321⟩ .empty .empty))))
theorem b1 : SubtreeBound4 4 3 false p1 :=
  checkPartition4_sound d1 _ _ _ _ (by decide +kernel)
noncomputable def p434 : PartialMachine 4 := unpackPartial4 15953624
noncomputable def d434 : SubtreeDB4 := (.node 16064756 ⟨3,3,false,p491,b491⟩ (.node 16018451 ⟨3,3,false,p471,b471⟩ (.node 15990668 ⟨3,3,false,p437,b437⟩ (.node 15981407 ⟨3,3,false,p436,b436⟩ (.node 15972146 ⟨3,3,false,p435,b435⟩ .empty .empty) .empty) (.node 15999929 ⟨3,4,false,p438,b438⟩ .empty .empty)) (.node 16036973 ⟨3,3,false,p473,b473⟩ (.node 16027712 ⟨3,3,false,p472,b472⟩ .empty .empty) (.node 16046234 ⟨3,4,false,p474,b474⟩ .empty .empty))) (.node 16111061 ⟨3,3,false,p607,b607⟩ (.node 16083278 ⟨3,3,false,p493,b493⟩ (.node 16074017 ⟨3,3,false,p492,b492⟩ .empty .empty) (.node 16092539 ⟨3,4,false,p494,b494⟩ .empty .empty)) (.node 16129583 ⟨3,3,false,p609,b609⟩ (.node 16120322 ⟨3,3,false,p608,b608⟩ .empty .empty) (.node 16138844 ⟨3,4,false,p610,b610⟩ .empty .empty))))
theorem b434 : SubtreeBound4 4 3 false p434 :=
  checkPartition4_sound d434 _ _ _ _ (by decide +kernel)
noncomputable def p708 : PartialMachine 4 := unpackPartial4 24121826
noncomputable def d708 : SubtreeDB4 := (.node 21637184318 ⟨3,4,false,p781,b781⟩ (.node 12631741613 ⟨3,4,false,p745,b745⟩ (.node 7228475990 ⟨3,4,false,p711,b711⟩ (.node 5427387449 ⟨3,4,false,p710,b710⟩ (.node 3626298908 ⟨3,4,false,p709,b709⟩ .empty .empty) .empty) (.node 9029564531 ⟨3,4,false,p712,b712⟩ .empty .empty)) (.node 16233918695 ⟨3,4,false,p747,b747⟩ (.node 14432830154 ⟨3,4,false,p746,b746⟩ .empty .empty) (.node 18035007236 ⟨3,4,false,p748,b748⟩ .empty .empty))) (.node 30642627023 ⟨3,4,false,p993,b993⟩ (.node 25239361400 ⟨3,4,false,p895,b895⟩ (.node 23438272859 ⟨3,4,false,p894,b894⟩ .empty .empty) (.node 27040449941 ⟨3,4,false,p896,b896⟩ .empty .empty)) (.node 34244804105 ⟨3,4,false,p1075,b1075⟩ (.node 32443715564 ⟨3,4,false,p994,b994⟩ .empty .empty) (.node 36045892646 ⟨3,4,false,p1076,b1076⟩ .empty .empty))))
theorem b708 : SubtreeBound4 4 4 false p708 :=
  checkPartition4_sound d708 _ _ _ _ (by decide +kernel)
noncomputable def p1176 : PartialMachine 4 := unpackPartial4 44542331
noncomputable def d1176 : SubtreeDB4 := (.node 1073735783 ⟨3,4,false,p1265,b1265⟩ (.node 644905178 ⟨3,4,false,p1261,b1261⟩ (.node 387606815 ⟨3,4,false,p1227,b1227⟩ (.node 301840694 ⟨3,4,false,p1178,b1178⟩ (.node 216074573 ⟨3,4,false,p1177,b1177⟩ .empty .empty) .empty) (.node 473372936 ⟨3,4,false,p1228,b1228⟩ .empty .empty)) (.node 816437420 ⟨3,4,false,p1263,b1263⟩ (.node 730671299 ⟨3,4,false,p1262,b1262⟩ .empty .empty) (.node 902203541 ⟨3,4,false,p1264,b1264⟩ .empty .empty))) (.node 1502566388 ⟨3,4,false,p1637,b1637⟩ (.node 1245268025 ⟨3,4,false,p1523,b1523⟩ (.node 1159501904 ⟨3,4,false,p1378,b1378⟩ .empty .empty) (.node 1331034146 ⟨3,4,false,p1524,b1524⟩ .empty .empty)) (.node 1674098630 ⟨3,4,false,p1687,b1687⟩ (.node 1588332509 ⟨3,4,false,p1638,b1638⟩ .empty .empty) (.node 1759864751 ⟨3,4,false,p1688,b1688⟩ .empty .empty))))
theorem b1176 : SubtreeBound4 4 4 false p1176 :=
  checkPartition4_sound d1176 _ _ _ _ (by decide +kernel)
noncomputable def p1689 : PartialMachine 4 := unpackPartial4 52710533
noncomputable def d1689 : SubtreeDB4 := (.node 52710785 ⟨3,3,false,p2194,b2194⟩ (.node 52710680 ⟨3,3,false,p1918,b1918⟩ (.node 52710617 ⟨3,3,false,p1692,b1692⟩ (.node 52710596 ⟨3,3,false,p1691,b1691⟩ (.node 52710575 ⟨3,3,false,p1690,b1690⟩ .empty .empty) .empty) (.node 52710638 ⟨3,4,false,p1773,b1773⟩ .empty .empty)) (.node 52710722 ⟨3,3,false,p2000,b2000⟩ (.node 52710701 ⟨3,3,false,p1919,b1919⟩ .empty .empty) (.node 52710743 ⟨3,4,false,p2081,b2081⟩ .empty .empty))) (.node 52710890 ⟨3,3,false,p2422,b2422⟩ (.node 52710827 ⟨3,3,false,p2276,b2276⟩ (.node 52710806 ⟨3,3,false,p2275,b2275⟩ .empty .empty) (.node 52710848 ⟨3,4,false,p2277,b2277⟩ .empty .empty)) (.node 52710932 ⟨3,3,false,p2504,b2504⟩ (.node 52710911 ⟨3,3,false,p2423,b2423⟩ .empty .empty) (.node 52710953 ⟨3,4,false,p2505,b2505⟩ .empty .empty))))
theorem b1689 : SubtreeBound4 4 3 false p1689 :=
  checkPartition4_sound d1689 _ _ _ _ (by decide +kernel)
noncomputable def p2682 : PartialMachine 4 := unpackPartial4 56794634
noncomputable def d2682 : SubtreeDB4 := (.node 56905766 ⟨3,3,false,p2963,b2963⟩ (.node 56859461 ⟨3,3,false,p2783,b2783⟩ (.node 56831678 ⟨3,3,false,p2685,b2685⟩ (.node 56822417 ⟨3,3,false,p2684,b2684⟩ (.node 56813156 ⟨3,3,false,p2683,b2683⟩ .empty .empty) .empty) (.node 56840939 ⟨3,4,false,p2686,b2686⟩ .empty .empty)) (.node 56877983 ⟨3,3,false,p2865,b2865⟩ (.node 56868722 ⟨3,3,false,p2864,b2864⟩ .empty .empty) (.node 56887244 ⟨3,4,false,p2866,b2866⟩ .empty .empty))) (.node 56952071 ⟨3,3,false,p3079,b3079⟩ (.node 56924288 ⟨3,3,false,p2965,b2965⟩ (.node 56915027 ⟨3,3,false,p2964,b2964⟩ .empty .empty) (.node 56933549 ⟨3,4,false,p2966,b2966⟩ .empty .empty)) (.node 56970593 ⟨3,3,false,p3161,b3161⟩ (.node 56961332 ⟨3,3,false,p3160,b3160⟩ .empty .empty) (.node 56979854 ⟨3,4,false,p3162,b3162⟩ .empty .empty))))
theorem b2682 : SubtreeBound4 4 3 false p2682 :=
  checkPartition4_sound d2682 _ _ _ _ (by decide +kernel)
noncomputable def p3308 : PartialMachine 4 := unpackPartial4 64962836
noncomputable def d3308 : SubtreeDB4 := (.node 21678025328 ⟨3,4,false,p3845,b3845⟩ (.node 12672582623 ⟨3,4,false,p3489,b3489⟩ (.node 7269317000 ⟨3,4,false,p3311,b3311⟩ (.node 5468228459 ⟨3,4,false,p3310,b3310⟩ (.node 3667139918 ⟨3,4,false,p3309,b3309⟩ .empty .empty) .empty) (.node 9070405541 ⟨3,4,false,p3408,b3408⟩ .empty .empty)) (.node 16274759705 ⟨3,4,false,p3699,b3699⟩ (.node 14473671164 ⟨3,4,false,p3602,b3602⟩ .empty .empty) (.node 18075848246 ⟨3,4,false,p3796,b3796⟩ .empty .empty))) (.node 30683468033 ⟨3,4,false,p4105,b4105⟩ (.node 25280202410 ⟨3,4,false,p4007,b4007⟩ (.node 23479113869 ⟨3,4,false,p4006,b4006⟩ .empty .empty) (.node 27081290951 ⟨3,4,false,p4008,b4008⟩ .empty .empty)) (.node 34285645115 ⟨3,4,false,p4379,b4379⟩ (.node 32484556574 ⟨3,4,false,p4250,b4250⟩ .empty .empty) (.node 36086733656 ⟨3,4,false,p4380,b4380⟩ .empty .empty))))
theorem b3308 : SubtreeBound4 4 4 false p3308 :=
  checkPartition4_sound d3308 _ _ _ _ (by decide +kernel)
noncomputable def p4462 : PartialMachine 4 := unpackPartial4 77215139
noncomputable def d4462 : SubtreeDB4 := (.node 77326271 ⟨3,3,false,p4759,b4759⟩ (.node 77279966 ⟨3,3,false,p4691,b4691⟩ (.node 77252183 ⟨3,3,false,p4545,b4545⟩ (.node 77242922 ⟨3,3,false,p4544,b4544⟩ (.node 77233661 ⟨3,3,false,p4463,b4463⟩ .empty .empty) .empty) (.node 77261444 ⟨3,4,false,p4546,b4546⟩ .empty .empty)) (.node 77298488 ⟨3,3,false,p4693,b4693⟩ (.node 77289227 ⟨3,3,false,p4692,b4692⟩ .empty .empty) (.node 77307749 ⟨3,4,false,p4694,b4694⟩ .empty .empty))) (.node 77372576 ⟨3,3,false,p5035,b5035⟩ (.node 77344793 ⟨3,3,false,p4841,b4841⟩ (.node 77335532 ⟨3,3,false,p4840,b4840⟩ .empty .empty) (.node 77354054 ⟨3,4,false,p4842,b4842⟩ .empty .empty)) (.node 77391098 ⟨3,3,false,p5037,b5037⟩ (.node 77381837 ⟨3,3,false,p5036,b5036⟩ .empty .empty) (.node 77400359 ⟨3,4,false,p5038,b5038⟩ .empty .empty))))
theorem b4462 : SubtreeBound4 4 3 false p4462 :=
  checkPartition4_sound d4462 _ _ _ _ (by decide +kernel)
noncomputable def p5136 : PartialMachine 4 := unpackPartial4 85383341
noncomputable def d5136 : SubtreeDB4 := (.node 1114576793 ⟨3,4,false,p5497,b5497⟩ (.node 685746188 ⟨3,4,false,p5493,b5493⟩ (.node 428447825 ⟨3,4,false,p5411,b5411⟩ (.node 342681704 ⟨3,4,false,p5266,b5266⟩ (.node 256915583 ⟨3,4,false,p5137,b5137⟩ .empty .empty) .empty) (.node 514213946 ⟨3,4,false,p5412,b5412⟩ .empty .empty)) (.node 857278430 ⟨3,4,false,p5495,b5495⟩ (.node 771512309 ⟨3,4,false,p5494,b5494⟩ .empty .empty) (.node 943044551 ⟨3,4,false,p5496,b5496⟩ .empty .empty))) (.node 1543407398 ⟨3,4,false,p6125,b6125⟩ (.node 1286109035 ⟨3,4,false,p5899,b5899⟩ (.node 1200342914 ⟨3,4,false,p5690,b5690⟩ .empty .empty) (.node 1371875156 ⟨3,4,false,p5980,b5980⟩ .empty .empty)) (.node 1714939640 ⟨3,4,false,p6223,b6223⟩ (.node 1629173519 ⟨3,4,false,p6126,b6126⟩ .empty .empty) (.node 1800705761 ⟨3,4,false,p6224,b6224⟩ .empty .empty))))
theorem b5136 : SubtreeBound4 4 4 false p5136 :=
  checkPartition4_sound d5136 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part064
