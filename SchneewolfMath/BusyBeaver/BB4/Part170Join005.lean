import SchneewolfMath.BusyBeaver.BB4.Part170Join000
import SchneewolfMath.BusyBeaver.BB4.Part170Join001
import SchneewolfMath.BusyBeaver.BB4.Part170Join002
import SchneewolfMath.BusyBeaver.BB4.Part170Join003
import SchneewolfMath.BusyBeaver.BB4.Part170Join004
import SchneewolfMath.BusyBeaver.BB4.Part170Tree000
import SchneewolfMath.BusyBeaver.BB4.Part170Tree001
import SchneewolfMath.BusyBeaver.BB4.Part170Tree004
import SchneewolfMath.BusyBeaver.BB4.Part170Tree005
import SchneewolfMath.BusyBeaver.BB4.Part170Tree006
import SchneewolfMath.BusyBeaver.BB4.Part170Tree007
import SchneewolfMath.BusyBeaver.BB4.Part170Tree008
import SchneewolfMath.BusyBeaver.BB4.Part170Tree009
import SchneewolfMath.BusyBeaver.BB4.Part170Tree012
import SchneewolfMath.BusyBeaver.BB4.Part170Tree013
import SchneewolfMath.BusyBeaver.BB4.Part170Tree015
import SchneewolfMath.BusyBeaver.BB4.Part170Tree018
import SchneewolfMath.BusyBeaver.BB4.Part170Tree019
import SchneewolfMath.BusyBeaver.BB4.Part170Tree021
import SchneewolfMath.BusyBeaver.BB4.Part170Tree022
import SchneewolfMath.BusyBeaver.BB4.Part170Tree023
import SchneewolfMath.BusyBeaver.BB4.Part170Tree024
import SchneewolfMath.BusyBeaver.BB4.Part170Tree025
import SchneewolfMath.BusyBeaver.BB4.Part170Tree026
import SchneewolfMath.BusyBeaver.BB4.Part170Tree030
import SchneewolfMath.BusyBeaver.BB4.Part170Tree034
import SchneewolfMath.BusyBeaver.BB4.Part170Tree035
import SchneewolfMath.BusyBeaver.BB4.Part170Tree036
import SchneewolfMath.BusyBeaver.BB4.Part170Tree039
import SchneewolfMath.BusyBeaver.BB4.Part170Tree040
import SchneewolfMath.BusyBeaver.BB4.Part170Tree041
import SchneewolfMath.BusyBeaver.BB4.Part170Tree046
import SchneewolfMath.BusyBeaver.BB4.Part170Tree055
import SchneewolfMath.BusyBeaver.BB4.Part170Tree056
import SchneewolfMath.BusyBeaver.BB4.Part170Tree057
import SchneewolfMath.BusyBeaver.BB4.Part170Tree062
import SchneewolfMath.BusyBeaver.BB4.Part170Tree063
import SchneewolfMath.BusyBeaver.BB4.Part170Tree065
import SchneewolfMath.BusyBeaver.BB4.Part170Tree066
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def p2 : PartialMachine 4 := unpackPartial4 277725060
noncomputable def d2 : SubtreeDB4 := (.node 280058832 ⟨3,4,false,p267,b267⟩ (.node 279086427 ⟨3,4,false,p7,b7⟩ (.node 278502984 ⟨3,4,false,p5,b5⟩ (.node 278308503 ⟨3,4,false,p4,b4⟩ (.node 278114022 ⟨3,4,false,p3,b3⟩ .empty .empty) .empty) (.node 278697465 ⟨3,4,false,p6,b6⟩ .empty .empty)) (.node 279475389 ⟨3,4,false,p185,b185⟩ (.node 279280908 ⟨3,4,false,p120,b120⟩ .empty .empty) (.node 279669870 ⟨3,4,false,p186,b186⟩ .empty .empty))) (.node 281031237 ⟨3,4,false,p447,b447⟩ (.node 280447794 ⟨3,4,false,p445,b445⟩ (.node 280253313 ⟨3,4,false,p444,b444⟩ .empty .empty) (.node 280642275 ⟨3,4,false,p446,b446⟩ .empty .empty)) (.node 281420199 ⟨3,4,false,p785,b785⟩ (.node 281225718 ⟨3,4,false,p656,b656⟩ .empty .empty) (.node 281614680 ⟨3,4,false,p850,b850⟩ .empty .empty))))
theorem b2 : SubtreeBound4 4 4 false p2 :=
  checkPartition4_sound d2 _ _ _ _ (by decide +kernel)
noncomputable def p1027 : PartialMachine 4 := unpackPartial4 363491181
noncomputable def d1027 : SubtreeDB4 := (.node 365824953 ⟨3,4,false,p1100,b1100⟩ (.node 364852548 ⟨3,4,false,p1032,b1032⟩ (.node 364269105 ⟨3,4,false,p1030,b1030⟩ (.node 364074624 ⟨3,4,false,p1029,b1029⟩ (.node 363880143 ⟨3,4,false,p1028,b1028⟩ .empty .empty) .empty) (.node 364463586 ⟨3,4,false,p1031,b1031⟩ .empty .empty)) (.node 365241510 ⟨3,4,false,p1098,b1098⟩ (.node 365047029 ⟨3,4,false,p1033,b1033⟩ .empty .empty) (.node 365435991 ⟨3,4,false,p1099,b1099⟩ .empty .empty))) (.node 366797358 ⟨3,4,false,p1296,b1296⟩ (.node 366213915 ⟨3,4,false,p1294,b1294⟩ (.node 366019434 ⟨3,4,false,p1293,b1293⟩ .empty .empty) (.node 366408396 ⟨3,4,false,p1295,b1295⟩ .empty .empty)) (.node 367186320 ⟨3,4,false,p1490,b1490⟩ (.node 366991839 ⟨3,4,false,p1489,b1489⟩ .empty .empty) (.node 367380801 ⟨3,4,false,p1587,b1587⟩ .empty .empty))))
theorem b1027 : SubtreeBound4 4 4 false p1027 :=
  checkPartition4_sound d1027 _ _ _ _ (by decide +kernel)
noncomputable def p1589 : PartialMachine 4 := unpackPartial4 620789544
noncomputable def d1589 : SubtreeDB4 := (.node 620900676 ⟨3,4,false,p2222,b2222⟩ (.node 620854371 ⟨3,4,false,p1994,b1994⟩ (.node 620826588 ⟨3,4,false,p1848,b1848⟩ (.node 620817327 ⟨3,4,false,p1735,b1735⟩ (.node 620808066 ⟨3,4,false,p1590,b1590⟩ .empty .empty) .empty) (.node 620835849 ⟨3,4,false,p1849,b1849⟩ .empty .empty)) (.node 620872893 ⟨3,4,false,p2156,b2156⟩ (.node 620863632 ⟨3,4,false,p1995,b1995⟩ .empty .empty) (.node 620882154 ⟨3,4,false,p2221,b2221⟩ .empty .empty))) (.node 620946981 ⟨3,4,false,p2642,b2642⟩ (.node 620919198 ⟨3,4,false,p2480,b2480⟩ (.node 620909937 ⟨3,4,false,p2367,b2367⟩ .empty .empty) (.node 620928459 ⟨3,4,false,p2481,b2481⟩ .empty .empty)) (.node 620965503 ⟨3,4,false,p3012,b3012⟩ (.node 620956242 ⟨3,4,false,p2835,b2835⟩ .empty .empty) (.node 620974764 ⟨3,4,false,p3173,b3173⟩ .empty .empty))))
theorem b1589 : SubtreeBound4 4 4 false p1589 :=
  checkPartition4_sound d1589 _ _ _ _ (by decide +kernel)
noncomputable def p3174 : PartialMachine 4 := unpackPartial4 706555665
noncomputable def d3174 : SubtreeDB4 := (.node 708889437 ⟨3,4,false,p3599,b3599⟩ (.node 707917032 ⟨3,4,false,p3179,b3179⟩ (.node 707333589 ⟨3,4,false,p3177,b3177⟩ (.node 707139108 ⟨3,4,false,p3176,b3176⟩ (.node 706944627 ⟨3,4,false,p3175,b3175⟩ .empty .empty) .empty) (.node 707528070 ⟨3,4,false,p3178,b3178⟩ .empty .empty)) (.node 708305994 ⟨3,4,false,p3469,b3469⟩ (.node 708111513 ⟨3,4,false,p3340,b3340⟩ .empty .empty) (.node 708500475 ⟨3,4,false,p3470,b3470⟩ .empty .empty))) (.node 709861842 ⟨3,4,false,p3923,b3923⟩ (.node 709278399 ⟨3,4,false,p3793,b3793⟩ (.node 709083918 ⟨3,4,false,p3792,b3792⟩ .empty .empty) (.node 709472880 ⟨3,4,false,p3794,b3794⟩ .empty .empty)) (.node 710250804 ⟨3,4,false,p4309,b4309⟩ (.node 710056323 ⟨3,4,false,p4132,b4132⟩ .empty .empty) (.node 710445285 ⟨3,4,false,p4422,b4422⟩ .empty .empty))))
theorem b3174 : SubtreeBound4 4 4 false p3174 :=
  checkPartition4_sound d3174 _ _ _ _ (by decide +kernel)
noncomputable def p4583 : PartialMachine 4 := unpackPartial4 792321786
noncomputable def d4583 : SubtreeDB4 := (.node 794655558 ⟨3,4,false,p4736,b4736⟩ (.node 793683153 ⟨3,4,false,p4588,b4588⟩ (.node 793099710 ⟨3,4,false,p4586,b4586⟩ (.node 792905229 ⟨3,4,false,p4585,b4585⟩ (.node 792710748 ⟨3,4,false,p4584,b4584⟩ .empty .empty) .empty) (.node 793294191 ⟨3,4,false,p4587,b4587⟩ .empty .empty)) (.node 794072115 ⟨3,4,false,p4686,b4686⟩ (.node 793877634 ⟨3,4,false,p4637,b4637⟩ .empty .empty) (.node 794266596 ⟨3,4,false,p4687,b4687⟩ .empty .empty))) (.node 795627963 ⟨3,4,false,p4916,b4916⟩ (.node 795044520 ⟨3,4,false,p4914,b4914⟩ (.node 794850039 ⟨3,4,false,p4913,b4913⟩ .empty .empty) (.node 795239001 ⟨3,4,false,p4915,b4915⟩ .empty .empty)) (.node 796016925 ⟨3,4,false,p5254,b5254⟩ (.node 795822444 ⟨3,4,false,p5125,b5125⟩ .empty .empty) (.node 796211406 ⟨3,4,false,p5303,b5303⟩ .empty .empty))))
theorem b4583 : SubtreeBound4 4 4 false p4583 :=
  checkPartition4_sound d4583 _ _ _ _ (by decide +kernel)
noncomputable def p5416 : PartialMachine 4 := unpackPartial4 878087907
noncomputable def d5416 : SubtreeDB4 := (.node 22491150399 ⟨3,4,false,p5777,b5777⟩ (.node 13485707694 ⟨3,4,false,p5581,b5581⟩ (.node 8082442071 ⟨3,4,false,p5531,b5531⟩ (.node 6281353530 ⟨3,4,false,p5418,b5418⟩ (.node 4480264989 ⟨3,4,false,p5417,b5417⟩ .empty .empty) .empty) (.node 9883530612 ⟨3,4,false,p5580,b5580⟩ .empty .empty)) (.node 17087884776 ⟨3,4,false,p5711,b5711⟩ (.node 15286796235 ⟨3,4,false,p5582,b5582⟩ .empty .empty) (.node 18888973317 ⟨3,4,false,p5776,b5776⟩ .empty .empty))) (.node 31496593104 ⟨3,4,false,p6133,b6133⟩ (.node 26093327481 ⟨3,4,false,p6035,b6035⟩ (.node 24292238940 ⟨3,4,false,p5922,b5922⟩ .empty .empty) (.node 27894416022 ⟨3,4,false,p6132,b6132⟩ .empty .empty)) (.node 35098770186 ⟨3,4,false,p6279,b6279⟩ (.node 33297681645 ⟨3,4,false,p6278,b6278⟩ .empty .empty) (.node 36899858727 ⟨3,4,false,p6408,b6408⟩ .empty .empty))))
theorem b5416 : SubtreeBound4 4 4 false p5416 :=
  checkPartition4_sound d5416 _ _ _ _ (by decide +kernel)
noncomputable def p6409 : PartialMachine 4 := unpackPartial4 1049620149
noncomputable def d6409 : SubtreeDB4 := (.node 1049731281 ⟨3,4,false,p7506,b7506⟩ (.node 1049684976 ⟨3,4,false,p6814,b6814⟩ (.node 1049657193 ⟨3,4,false,p6668,b6668⟩ (.node 1049647932 ⟨3,4,false,p6571,b6571⟩ (.node 1049638671 ⟨3,4,false,p6410,b6410⟩ .empty .empty) .empty) (.node 1049666454 ⟨3,4,false,p6669,b6669⟩ .empty .empty)) (.node 1049703498 ⟨3,4,false,p7120,b7120⟩ (.node 1049694237 ⟨3,4,false,p6943,b6943⟩ .empty .empty) (.node 1049712759 ⟨3,4,false,p7297,b7297⟩ .empty .empty))) (.node 1049777586 ⟨3,4,false,p7894,b7894⟩ (.node 1049749803 ⟨3,4,false,p7748,b7748⟩ (.node 1049740542 ⟨3,4,false,p7651,b7651⟩ .empty .empty) (.node 1049759064 ⟨3,4,false,p7749,b7749⟩ .empty .empty)) (.node 1049796108 ⟨3,4,false,p8232,b8232⟩ (.node 1049786847 ⟨3,4,false,p8087,b8087⟩ .empty .empty) (.node 1049805369 ⟨3,4,false,p8473,b8473⟩ .empty .empty))))
theorem b6409 : SubtreeBound4 4 4 false p6409 :=
  checkPartition4_sound d6409 _ _ _ _ (by decide +kernel)
noncomputable def p8666 : PartialMachine 4 := unpackPartial4 1135386270
noncomputable def d8666 : SubtreeDB4 := (.node 1137720042 ⟨3,4,false,p9075,b9075⟩ (.node 1136747637 ⟨3,4,false,p8671,b8671⟩ (.node 1136164194 ⟨3,4,false,p8669,b8669⟩ (.node 1135969713 ⟨3,4,false,p8668,b8668⟩ (.node 1135775232 ⟨3,4,false,p8667,b8667⟩ .empty .empty) .empty) (.node 1136358675 ⟨3,4,false,p8670,b8670⟩ .empty .empty)) (.node 1137136599 ⟨3,4,false,p8961,b8961⟩ (.node 1136942118 ⟨3,4,false,p8832,b8832⟩ .empty .empty) (.node 1137331080 ⟨3,4,false,p8962,b8962⟩ .empty .empty))) (.node 1138692447 ⟨3,4,false,p9255,b9255⟩ (.node 1138109004 ⟨3,4,false,p9253,b9253⟩ (.node 1137914523 ⟨3,4,false,p9252,b9252⟩ .empty .empty) (.node 1138303485 ⟨3,4,false,p9254,b9254⟩ .empty .empty)) (.node 1139081409 ⟨3,4,false,p9657,b9657⟩ (.node 1138886928 ⟨3,4,false,p9480,b9480⟩ .empty .empty) (.node 1139275890 ⟨3,4,false,p9738,b9738⟩ .empty .empty))))
theorem b8666 : SubtreeBound4 4 4 false p8666 :=
  checkPartition4_sound d8666 _ _ _ _ (by decide +kernel)
noncomputable def p9931 : PartialMachine 4 := unpackPartial4 1221152391
noncomputable def d9931 : SubtreeDB4 := (.node 1223486163 ⟨3,4,false,p10180,b10180⟩ (.node 1222513758 ⟨3,4,false,p9936,b9936⟩ (.node 1221930315 ⟨3,4,false,p9934,b9934⟩ (.node 1221735834 ⟨3,4,false,p9933,b9933⟩ (.node 1221541353 ⟨3,4,false,p9932,b9932⟩ .empty .empty) .empty) (.node 1222124796 ⟨3,4,false,p9935,b9935⟩ .empty .empty)) (.node 1222902720 ⟨3,4,false,p10098,b10098⟩ (.node 1222708239 ⟨3,4,false,p10033,b10033⟩ .empty .empty) (.node 1223097201 ⟨3,4,false,p10099,b10099⟩ .empty .empty))) (.node 1224458568 ⟨3,4,false,p10360,b10360⟩ (.node 1223875125 ⟨3,4,false,p10358,b10358⟩ (.node 1223680644 ⟨3,4,false,p10357,b10357⟩ .empty .empty) (.node 1224069606 ⟨3,4,false,p10359,b10359⟩ .empty .empty)) (.node 1224847530 ⟨3,4,false,p10746,b10746⟩ (.node 1224653049 ⟨3,4,false,p10585,b10585⟩ .empty .empty) (.node 1225042011 ⟨3,4,false,p10795,b10795⟩ .empty .empty))))
theorem b9931 : SubtreeBound4 4 4 false p9931 :=
  checkPartition4_sound d9931 _ _ _ _ (by decide +kernel)
noncomputable def p10925 : PartialMachine 4 := unpackPartial4 1478450754
noncomputable def d10925 : SubtreeDB4 := (.node 1478561886 ⟨3,4,false,p12182,b12182⟩ (.node 1478515581 ⟨3,4,false,p11586,b11586⟩ (.node 1478487798 ⟨3,4,false,p11232,b11232⟩ (.node 1478478537 ⟨3,4,false,p11103,b11103⟩ (.node 1478469276 ⟨3,4,false,p10926,b10926⟩ .empty .empty) .empty) (.node 1478497059 ⟨3,4,false,p11409,b11409⟩ .empty .empty)) (.node 1478534103 ⟨3,4,false,p11796,b11796⟩ (.node 1478524842 ⟨3,4,false,p11587,b11587⟩ .empty .empty) (.node 1478543364 ⟨3,4,false,p11973,b11973⟩ .empty .empty))) (.node 1478608191 ⟨3,4,false,p12874,b12874⟩ (.node 1478580408 ⟨3,4,false,p12472,b12472⟩ (.node 1478571147 ⟨3,4,false,p12359,b12359⟩ .empty .empty) (.node 1478589669 ⟨3,4,false,p12649,b12649⟩ .empty .empty)) (.node 1478626713 ⟨3,4,false,p13276,b13276⟩ (.node 1478617452 ⟨3,4,false,p13099,b13099⟩ .empty .empty) (.node 1478635974 ⟨3,4,false,p13469,b13469⟩ .empty .empty))))
theorem b10925 : SubtreeBound4 4 4 false p10925 :=
  checkPartition4_sound d10925 _ _ _ _ (by decide +kernel)
noncomputable def p13647 : PartialMachine 4 := unpackPartial4 1649982996
noncomputable def d13647 : SubtreeDB4 := (.node 1652316768 ⟨3,4,false,p14136,b14136⟩ (.node 1651344363 ⟨3,4,false,p13924,b13924⟩ (.node 1650760920 ⟨3,4,false,p13858,b13858⟩ (.node 1650566439 ⟨3,4,false,p13761,b13761⟩ (.node 1650371958 ⟨3,4,false,p13648,b13648⟩ .empty .empty) .empty) (.node 1650955401 ⟨3,4,false,p13859,b13859⟩ .empty .empty)) (.node 1651733325 ⟨3,4,false,p14086,b14086⟩ (.node 1651538844 ⟨3,4,false,p14005,b14005⟩ .empty .empty) (.node 1651927806 ⟨3,4,false,p14087,b14087⟩ .empty .empty))) (.node 1653289173 ⟨3,4,false,p14588,b14588⟩ (.node 1652705730 ⟨3,4,false,p14490,b14490⟩ (.node 1652511249 ⟨3,4,false,p14345,b14345⟩ .empty .empty) (.node 1652900211 ⟨3,4,false,p14491,b14491⟩ .empty .empty)) (.node 1653678135 ⟨3,4,false,p15006,b15006⟩ (.node 1653483654 ⟨3,4,false,p14813,b14813⟩ .empty .empty) (.node 1653872616 ⟨3,4,false,p15103,b15103⟩ .empty .empty))))
theorem b13647 : SubtreeBound4 4 4 false p13647 :=
  checkPartition4_sound d13647 _ _ _ _ (by decide +kernel)
noncomputable def p15216 : PartialMachine 4 := unpackPartial4 1735749117
noncomputable def d15216 : SubtreeDB4 := (.node 23348811609 ⟨3,4,false,p15817,b15817⟩ (.node 14343368904 ⟨3,4,false,p15573,b15573⟩ (.node 8940103281 ⟨3,4,false,p15523,b15523⟩ (.node 7139014740 ⟨3,4,false,p15330,b15330⟩ (.node 5337926199 ⟨3,4,false,p15217,b15217⟩ .empty .empty) .empty) (.node 10741191822 ⟨3,4,false,p15572,b15572⟩ .empty .empty)) (.node 17945545986 ⟨3,4,false,p15751,b15751⟩ (.node 16144457445 ⟨3,4,false,p15574,b15574⟩ .empty .empty) (.node 19746634527 ⟨3,4,false,p15816,b15816⟩ .empty .empty))) (.node 32354254314 ⟨3,4,false,p16317,b16317⟩ (.node 26950988691 ⟨3,4,false,p16219,b16219⟩ (.node 25149900150 ⟨3,4,false,p16010,b16010⟩ .empty .empty) (.node 28752077232 ⟨3,4,false,p16316,b16316⟩ .empty .empty)) (.node 35956431396 ⟨3,4,false,p16591,b16591⟩ (.node 34155342855 ⟨3,4,false,p16462,b16462⟩ .empty .empty) (.node 37757519937 ⟨3,4,false,p16720,b16720⟩ .empty .empty))))
theorem b15216 : SubtreeBound4 4 4 false p15216 :=
  checkPartition4_sound d15216 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part170
