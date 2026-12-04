import SchneewolfMath.BusyBeaver.BB4.Part176Join000
import SchneewolfMath.BusyBeaver.BB4.Part176Join001
import SchneewolfMath.BusyBeaver.BB4.Part176Join002
import SchneewolfMath.BusyBeaver.BB4.Part176Join003
import SchneewolfMath.BusyBeaver.BB4.Part176Tree000
import SchneewolfMath.BusyBeaver.BB4.Part176Tree001
import SchneewolfMath.BusyBeaver.BB4.Part176Tree002
import SchneewolfMath.BusyBeaver.BB4.Part176Tree003
import SchneewolfMath.BusyBeaver.BB4.Part176Tree004
import SchneewolfMath.BusyBeaver.BB4.Part176Tree006
import SchneewolfMath.BusyBeaver.BB4.Part176Tree008
import SchneewolfMath.BusyBeaver.BB4.Part176Tree009
import SchneewolfMath.BusyBeaver.BB4.Part176Tree010
import SchneewolfMath.BusyBeaver.BB4.Part176Tree011
import SchneewolfMath.BusyBeaver.BB4.Part176Tree012
import SchneewolfMath.BusyBeaver.BB4.Part176Tree014
import SchneewolfMath.BusyBeaver.BB4.Part176Tree017
import SchneewolfMath.BusyBeaver.BB4.Part176Tree018
import SchneewolfMath.BusyBeaver.BB4.Part176Tree019
import SchneewolfMath.BusyBeaver.BB4.Part176Tree020
import SchneewolfMath.BusyBeaver.BB4.Part176Tree021
import SchneewolfMath.BusyBeaver.BB4.Part176Tree022
import SchneewolfMath.BusyBeaver.BB4.Part176Tree023
import SchneewolfMath.BusyBeaver.BB4.Part176Tree026
import SchneewolfMath.BusyBeaver.BB4.Part176Tree027
import SchneewolfMath.BusyBeaver.BB4.Part176Tree029
import SchneewolfMath.BusyBeaver.BB4.Part176Tree032
import SchneewolfMath.BusyBeaver.BB4.Part176Tree033
import SchneewolfMath.BusyBeaver.BB4.Part176Tree034
import SchneewolfMath.BusyBeaver.BB4.Part176Tree035
import SchneewolfMath.BusyBeaver.BB4.Part176Tree036
import SchneewolfMath.BusyBeaver.BB4.Part176Tree037
import SchneewolfMath.BusyBeaver.BB4.Part176Tree040
import SchneewolfMath.BusyBeaver.BB4.Part176Tree041
import SchneewolfMath.BusyBeaver.BB4.Part176Tree042
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part176
noncomputable def p4 : PartialMachine 4 := unpackPartial4 54071910
noncomputable def d4 : SubtreeDB4 := (.node 1083265362 ⟨3,4,false,p285,b285⟩ (.node 654434757 ⟨3,4,false,p9,b9⟩ (.node 397136394 ⟨3,4,false,p7,b7⟩ (.node 311370273 ⟨3,4,false,p6,b6⟩ (.node 225604152 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 482902515 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 825966999 ⟨3,4,false,p171,b171⟩ (.node 740200878 ⟨3,4,false,p170,b170⟩ .empty .empty) (.node 911733120 ⟨3,4,false,p172,b172⟩ .empty .empty))) (.node 1512095967 ⟨3,4,false,p481,b481⟩ (.node 1254797604 ⟨3,4,false,p479,b479⟩ (.node 1169031483 ⟨3,4,false,p478,b478⟩ .empty .empty) (.node 1340563725 ⟨3,4,false,p480,b480⟩ .empty .empty)) (.node 1683628209 ⟨3,4,false,p643,b643⟩ (.node 1597862088 ⟨3,4,false,p642,b642⟩ .empty .empty) (.node 1769394330 ⟨3,4,false,p756,b756⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p965 : PartialMachine 4 := unpackPartial4 54460872
noncomputable def d965 : SubtreeDB4 := (.node 54461124 ⟨3,3,false,p1470,b1470⟩ (.node 54461019 ⟨3,3,false,p1162,b1162⟩ (.node 54460956 ⟨3,3,false,p968,b968⟩ (.node 54460935 ⟨3,3,false,p967,b967⟩ (.node 54460914 ⟨3,3,false,p966,b966⟩ .empty .empty) .empty) (.node 54460977 ⟨3,4,false,p1049,b1049⟩ .empty .empty)) (.node 54461061 ⟨3,3,false,p1244,b1244⟩ (.node 54461040 ⟨3,3,false,p1163,b1163⟩ .empty .empty) (.node 54461082 ⟨3,4,false,p1245,b1245⟩ .empty .empty))) (.node 54461229 ⟨3,3,false,p1698,b1698⟩ (.node 54461166 ⟨3,3,false,p1552,b1552⟩ (.node 54461145 ⟨3,3,false,p1551,b1551⟩ .empty .empty) (.node 54461187 ⟨3,4,false,p1553,b1553⟩ .empty .empty)) (.node 54461271 ⟨3,3,false,p1860,b1860⟩ (.node 54461250 ⟨3,3,false,p1779,b1779⟩ .empty .empty) (.node 54461292 ⟨3,4,false,p1941,b1941⟩ .empty .empty))))
theorem b965 : SubtreeBound4 4 3 false p965 :=
  checkPartition4_sound d965 _ _ _ _ (by decide +kernel)
noncomputable def p2150 : PartialMachine 4 := unpackPartial4 54655353
noncomputable def d2150 : SubtreeDB4 := (.node 54766485 ⟨3,3,false,p2575,b2575⟩ (.node 54720180 ⟨3,3,false,p2251,b2251⟩ (.node 54692397 ⟨3,3,false,p2153,b2153⟩ (.node 54683136 ⟨3,3,false,p2152,b2152⟩ (.node 54673875 ⟨3,3,false,p2151,b2151⟩ .empty .empty) .empty) (.node 54701658 ⟨3,4,false,p2154,b2154⟩ .empty .empty)) (.node 54738702 ⟨3,3,false,p2333,b2333⟩ (.node 54729441 ⟨3,3,false,p2332,b2332⟩ .empty .empty) (.node 54747963 ⟨3,4,false,p2334,b2334⟩ .empty .empty))) (.node 54812790 ⟨3,3,false,p2771,b2771⟩ (.node 54785007 ⟨3,3,false,p2657,b2657⟩ (.node 54775746 ⟨3,3,false,p2656,b2656⟩ .empty .empty) (.node 54794268 ⟨3,4,false,p2658,b2658⟩ .empty .empty)) (.node 54831312 ⟨3,3,false,p2853,b2853⟩ (.node 54822051 ⟨3,3,false,p2852,b2852⟩ .empty .empty) (.node 54840573 ⟨3,4,false,p2854,b2854⟩ .empty .empty))))
theorem b2150 : SubtreeBound4 4 3 false p2150 :=
  checkPartition4_sound d2150 _ _ _ _ (by decide +kernel)
noncomputable def p3064 : PartialMachine 4 := unpackPartial4 55044315
noncomputable def d3064 : SubtreeDB4 := (.node 21668106807 ⟨3,4,false,p3601,b3601⟩ (.node 12662664102 ⟨3,4,false,p3245,b3245⟩ (.node 7259398479 ⟨3,4,false,p3067,b3067⟩ (.node 5458309938 ⟨3,4,false,p3066,b3066⟩ (.node 3657221397 ⟨3,4,false,p3065,b3065⟩ .empty .empty) .empty) (.node 9060487020 ⟨3,4,false,p3180,b3180⟩ .empty .empty)) (.node 16264841184 ⟨3,4,false,p3551,b3551⟩ (.node 14463752643 ⟨3,4,false,p3422,b3422⟩ .empty .empty) (.node 18065929725 ⟨3,4,false,p3552,b3552⟩ .empty .empty))) (.node 30673549512 ⟨3,4,false,p3829,b3829⟩ (.node 25270283889 ⟨3,4,false,p3715,b3715⟩ (.node 23469195348 ⟨3,4,false,p3714,b3714⟩ .empty .empty) (.node 27071372430 ⟨3,4,false,p3716,b3716⟩ .empty .empty)) (.node 34275726594 ⟨3,4,false,p4103,b4103⟩ (.node 32474638053 ⟨3,4,false,p4006,b4006⟩ .empty .empty) (.node 36076815135 ⟨3,4,false,p4264,b4264⟩ .empty .empty))))
theorem b3064 : SubtreeBound4 4 4 false p3064 :=
  checkPartition4_sound d3064 _ _ _ _ (by decide +kernel)
noncomputable def p4425 : PartialMachine 4 := unpackPartial4 55433277
noncomputable def d4425 : SubtreeDB4 := (.node 55544409 ⟨3,3,false,p4882,b4882⟩ (.node 55498104 ⟨3,3,false,p4606,b4606⟩ (.node 55470321 ⟨3,3,false,p4508,b4508⟩ (.node 55461060 ⟨3,3,false,p4507,b4507⟩ (.node 55451799 ⟨3,3,false,p4426,b4426⟩ .empty .empty) .empty) (.node 55479582 ⟨3,4,false,p4509,b4509⟩ .empty .empty)) (.node 55516626 ⟨3,3,false,p4688,b4688⟩ (.node 55507365 ⟨3,3,false,p4687,b4687⟩ .empty .empty) (.node 55525887 ⟨3,4,false,p4689,b4689⟩ .empty .empty))) (.node 55590714 ⟨3,3,false,p5110,b5110⟩ (.node 55562931 ⟨3,3,false,p4964,b4964⟩ (.node 55553670 ⟨3,3,false,p4963,b4963⟩ .empty .empty) (.node 55572192 ⟨3,4,false,p4965,b4965⟩ .empty .empty)) (.node 55609236 ⟨3,3,false,p5192,b5192⟩ (.node 55599975 ⟨3,3,false,p5191,b5191⟩ .empty .empty) (.node 55618497 ⟨3,4,false,p5193,b5193⟩ .empty .empty))))
theorem b4425 : SubtreeBound4 4 3 false p4425 :=
  checkPartition4_sound d4425 _ _ _ _ (by decide +kernel)
noncomputable def p5404 : PartialMachine 4 := unpackPartial4 56016720
noncomputable def d5404 : SubtreeDB4 := (.node 1085210172 ⟨3,4,false,p5765,b5765⟩ (.node 656379567 ⟨3,4,false,p5409,b5409⟩ (.node 399081204 ⟨3,4,false,p5407,b5407⟩ (.node 313315083 ⟨3,4,false,p5406,b5406⟩ (.node 227548962 ⟨3,4,false,p5405,b5405⟩ .empty .empty) .empty) (.node 484847325 ⟨3,4,false,p5408,b5408⟩ .empty .empty)) (.node 827911809 ⟨3,4,false,p5651,b5651⟩ (.node 742145688 ⟨3,4,false,p5554,b5554⟩ .empty .empty) (.node 913677930 ⟨3,4,false,p5652,b5652⟩ .empty .empty))) (.node 1514040777 ⟨3,4,false,p5913,b5913⟩ (.node 1256742414 ⟨3,4,false,p5911,b5911⟩ (.node 1170976293 ⟨3,4,false,p5910,b5910⟩ .empty .empty) (.node 1342508535 ⟨3,4,false,p5912,b5912⟩ .empty .empty)) (.node 1685573019 ⟨3,4,false,p6251,b6251⟩ (.node 1599806898 ⟨3,4,false,p6106,b6106⟩ .empty .empty) (.node 1771339140 ⟨3,4,false,p6364,b6364⟩ .empty .empty))))
theorem b5404 : SubtreeBound4 4 4 false p5404 :=
  checkPartition4_sound d5404 _ _ _ _ (by decide +kernel)
noncomputable def p6525 : PartialMachine 4 := unpackPartial4 56405682
noncomputable def d6525 : SubtreeDB4 := (.node 56405934 ⟨3,3,false,p7110,b7110⟩ (.node 56405829 ⟨3,3,false,p6786,b6786⟩ (.node 56405766 ⟨3,3,false,p6608,b6608⟩ (.node 56405745 ⟨3,3,false,p6527,b6527⟩ (.node 56405724 ⟨3,3,false,p6526,b6526⟩ .empty .empty) .empty) (.node 56405787 ⟨3,4,false,p6609,b6609⟩ .empty .empty)) (.node 56405871 ⟨3,3,false,p6868,b6868⟩ (.node 56405850 ⟨3,3,false,p6787,b6787⟩ .empty .empty) (.node 56405892 ⟨3,4,false,p6869,b6869⟩ .empty .empty))) (.node 56406039 ⟨3,3,false,p7450,b7450⟩ (.node 56405976 ⟨3,3,false,p7272,b7272⟩ (.node 56405955 ⟨3,3,false,p7191,b7191⟩ .empty .empty) (.node 56405997 ⟨3,4,false,p7273,b7273⟩ .empty .empty)) (.node 56406081 ⟨3,3,false,p7612,b7612⟩ (.node 56406060 ⟨3,3,false,p7531,b7531⟩ .empty .empty) (.node 56406102 ⟨3,4,false,p7693,b7693⟩ .empty .empty))))
theorem b6525 : SubtreeBound4 4 3 false p6525 :=
  checkPartition4_sound d6525 _ _ _ _ (by decide +kernel)
noncomputable def p7950 : PartialMachine 4 := unpackPartial4 56600163
noncomputable def d7950 : SubtreeDB4 := (.node 56711295 ⟨3,3,false,p8375,b8375⟩ (.node 56664990 ⟨3,3,false,p8115,b8115⟩ (.node 56637207 ⟨3,3,false,p8033,b8033⟩ (.node 56627946 ⟨3,3,false,p8032,b8032⟩ (.node 56618685 ⟨3,3,false,p7951,b7951⟩ .empty .empty) .empty) (.node 56646468 ⟨3,4,false,p8034,b8034⟩ .empty .empty)) (.node 56683512 ⟨3,3,false,p8197,b8197⟩ (.node 56674251 ⟨3,3,false,p8196,b8196⟩ .empty .empty) (.node 56692773 ⟨3,4,false,p8198,b8198⟩ .empty .empty))) (.node 56757600 ⟨3,3,false,p8603,b8603⟩ (.node 56729817 ⟨3,3,false,p8457,b8457⟩ (.node 56720556 ⟨3,3,false,p8456,b8456⟩ .empty .empty) (.node 56739078 ⟨3,4,false,p8458,b8458⟩ .empty .empty)) (.node 56776122 ⟨3,3,false,p8685,b8685⟩ (.node 56766861 ⟨3,3,false,p8684,b8684⟩ .empty .empty) (.node 56785383 ⟨3,4,false,p8686,b8686⟩ .empty .empty))))
theorem b7950 : SubtreeBound4 4 3 false p7950 :=
  checkPartition4_sound d7950 _ _ _ _ (by decide +kernel)
noncomputable def p8879 : PartialMachine 4 := unpackPartial4 56794644
noncomputable def d8879 : SubtreeDB4 := (.node 56905776 ⟨3,3,false,p9224,b9224⟩ (.node 56859471 ⟨3,3,false,p9012,b9012⟩ (.node 56831688 ⟨3,3,false,p8882,b8882⟩ (.node 56822427 ⟨3,3,false,p8881,b8881⟩ (.node 56813166 ⟨3,3,false,p8880,b8880⟩ .empty .empty) .empty) (.node 56840949 ⟨3,4,false,p8883,b8883⟩ .empty .empty)) (.node 56877993 ⟨3,3,false,p9094,b9094⟩ (.node 56868732 ⟨3,3,false,p9093,b9093⟩ .empty .empty) (.node 56887254 ⟨3,4,false,p9095,b9095⟩ .empty .empty))) (.node 56952081 ⟨3,3,false,p9436,b9436⟩ (.node 56924298 ⟨3,3,false,p9306,b9306⟩ (.node 56915037 ⟨3,3,false,p9305,b9305⟩ .empty .empty) (.node 56933559 ⟨3,4,false,p9307,b9307⟩ .empty .empty)) (.node 56970603 ⟨3,3,false,p9518,b9518⟩ (.node 56961342 ⟨3,3,false,p9517,b9517⟩ .empty .empty) (.node 56979864 ⟨3,4,false,p9519,b9519⟩ .empty .empty))))
theorem b8879 : SubtreeBound4 4 3 false p8879 :=
  checkPartition4_sound d8879 _ _ _ _ (by decide +kernel)
noncomputable def p9696 : PartialMachine 4 := unpackPartial4 56989125
noncomputable def d9696 : SubtreeDB4 := (.node 21670051617 ⟨3,4,false,p10505,b10505⟩ (.node 12664608912 ⟨3,4,false,p10117,b10117⟩ (.node 7261343289 ⟨3,4,false,p10051,b10051⟩ (.node 5460254748 ⟨3,4,false,p9874,b9874⟩ (.node 3659166207 ⟨3,4,false,p9697,b9697⟩ .empty .empty) .empty) (.node 9062431830 ⟨3,4,false,p10052,b10052⟩ .empty .empty)) (.node 16266785994 ⟨3,4,false,p10439,b10439⟩ (.node 14465697453 ⟨3,4,false,p10310,b10310⟩ .empty .empty) (.node 18067874535 ⟨3,4,false,p10440,b10440⟩ .empty .empty))) (.node 30675494322 ⟨3,4,false,p10893,b10893⟩ (.node 25272228699 ⟨3,4,false,p10779,b10779⟩ (.node 23471140158 ⟨3,4,false,p10666,b10666⟩ .empty .empty) (.node 27073317240 ⟨3,4,false,p10780,b10780⟩ .empty .empty)) (.node 34277671404 ⟨3,4,false,p11263,b11263⟩ (.node 32476582863 ⟨3,4,false,p11118,b11118⟩ .empty .empty) (.node 36078759945 ⟨3,4,false,p11440,b11440⟩ .empty .empty))))
theorem b9696 : SubtreeBound4 4 4 false p9696 :=
  checkPartition4_sound d9696 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part176
