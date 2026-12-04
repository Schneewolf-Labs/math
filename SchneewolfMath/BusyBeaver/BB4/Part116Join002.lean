import SchneewolfMath.BusyBeaver.BB4.Part116Join000
import SchneewolfMath.BusyBeaver.BB4.Part116Join001
import SchneewolfMath.BusyBeaver.BB4.Part116Tree000
import SchneewolfMath.BusyBeaver.BB4.Part116Tree001
import SchneewolfMath.BusyBeaver.BB4.Part116Tree002
import SchneewolfMath.BusyBeaver.BB4.Part116Tree003
import SchneewolfMath.BusyBeaver.BB4.Part116Tree004
import SchneewolfMath.BusyBeaver.BB4.Part116Tree005
import SchneewolfMath.BusyBeaver.BB4.Part116Tree006
import SchneewolfMath.BusyBeaver.BB4.Part116Tree008
import SchneewolfMath.BusyBeaver.BB4.Part116Tree009
import SchneewolfMath.BusyBeaver.BB4.Part116Tree010
import SchneewolfMath.BusyBeaver.BB4.Part116Tree011
import SchneewolfMath.BusyBeaver.BB4.Part116Tree012
import SchneewolfMath.BusyBeaver.BB4.Part116Tree013
import SchneewolfMath.BusyBeaver.BB4.Part116Tree014
import SchneewolfMath.BusyBeaver.BB4.Part116Tree016
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part116
noncomputable def p2 : PartialMachine 4 := unpackPartial4 298141155
noncomputable def d2 : SubtreeDB4 := (.node 300474927 ⟨3,4,false,p11,b11⟩ (.node 299502522 ⟨3,4,false,p7,b7⟩ (.node 298919079 ⟨3,4,false,p5,b5⟩ (.node 298724598 ⟨3,4,false,p4,b4⟩ (.node 298530117 ⟨3,4,false,p3,b3⟩ .empty .empty) .empty) (.node 299113560 ⟨3,4,false,p6,b6⟩ .empty .empty)) (.node 299891484 ⟨3,4,false,p9,b9⟩ (.node 299697003 ⟨3,4,false,p8,b8⟩ .empty .empty) (.node 300085965 ⟨3,4,false,p10,b10⟩ .empty .empty))) (.node 301447332 ⟨3,4,false,p159,b159⟩ (.node 300863889 ⟨3,4,false,p157,b157⟩ (.node 300669408 ⟨3,4,false,p156,b156⟩ .empty .empty) (.node 301058370 ⟨3,4,false,p158,b158⟩ .empty .empty)) (.node 301836294 ⟨3,4,false,p161,b161⟩ (.node 301641813 ⟨3,4,false,p160,b160⟩ .empty .empty) (.node 302030775 ⟨3,4,false,p162,b162⟩ .empty .empty))))
theorem b2 : SubtreeBound4 4 4 false p2 :=
  checkPartition4_sound d2 _ _ _ _ (by decide +kernel)
noncomputable def p211 : PartialMachine 4 := unpackPartial4 383907276
noncomputable def d211 : SubtreeDB4 := (.node 386241048 ⟨3,4,false,p220,b220⟩ (.node 385268643 ⟨3,4,false,p216,b216⟩ (.node 384685200 ⟨3,4,false,p214,b214⟩ (.node 384490719 ⟨3,4,false,p213,b213⟩ (.node 384296238 ⟨3,4,false,p212,b212⟩ .empty .empty) .empty) (.node 384879681 ⟨3,4,false,p215,b215⟩ .empty .empty)) (.node 385657605 ⟨3,4,false,p218,b218⟩ (.node 385463124 ⟨3,4,false,p217,b217⟩ .empty .empty) (.node 385852086 ⟨3,4,false,p219,b219⟩ .empty .empty))) (.node 387213453 ⟨3,4,false,p416,b416⟩ (.node 386630010 ⟨3,4,false,p414,b414⟩ (.node 386435529 ⟨3,4,false,p413,b413⟩ .empty .empty) (.node 386824491 ⟨3,4,false,p415,b415⟩ .empty .empty)) (.node 387602415 ⟨3,4,false,p418,b418⟩ (.node 387407934 ⟨3,4,false,p417,b417⟩ .empty .empty) (.node 387796896 ⟨3,4,false,p419,b419⟩ .empty .empty))))
theorem b211 : SubtreeBound4 4 4 false p211 :=
  checkPartition4_sound d211 _ _ _ _ (by decide +kernel)
noncomputable def p422 : PartialMachine 4 := unpackPartial4 726971760
noncomputable def d422 : SubtreeDB4 := (.node 729305532 ⟨3,4,false,p431,b431⟩ (.node 728333127 ⟨3,4,false,p427,b427⟩ (.node 727749684 ⟨3,4,false,p425,b425⟩ (.node 727555203 ⟨3,4,false,p424,b424⟩ (.node 727360722 ⟨3,4,false,p423,b423⟩ .empty .empty) .empty) (.node 727944165 ⟨3,4,false,p426,b426⟩ .empty .empty)) (.node 728722089 ⟨3,4,false,p429,b429⟩ (.node 728527608 ⟨3,4,false,p428,b428⟩ .empty .empty) (.node 728916570 ⟨3,4,false,p430,b430⟩ .empty .empty))) (.node 730277937 ⟨3,4,false,p643,b643⟩ (.node 729694494 ⟨3,4,false,p577,b577⟩ (.node 729500013 ⟨3,4,false,p576,b576⟩ .empty .empty) (.node 729888975 ⟨3,4,false,p578,b578⟩ .empty .empty)) (.node 730666899 ⟨3,4,false,p645,b645⟩ (.node 730472418 ⟨3,4,false,p644,b644⟩ .empty .empty) (.node 730861380 ⟨3,4,false,p646,b646⟩ .empty .empty))))
theorem b422 : SubtreeBound4 4 4 false p422 :=
  checkPartition4_sound d422 _ _ _ _ (by decide +kernel)
noncomputable def p647 : PartialMachine 4 := unpackPartial4 812737881
noncomputable def d647 : SubtreeDB4 := (.node 815071653 ⟨3,4,false,p656,b656⟩ (.node 814099248 ⟨3,4,false,p652,b652⟩ (.node 813515805 ⟨3,4,false,p650,b650⟩ (.node 813321324 ⟨3,4,false,p649,b649⟩ (.node 813126843 ⟨3,4,false,p648,b648⟩ .empty .empty) .empty) (.node 813710286 ⟨3,4,false,p651,b651⟩ .empty .empty)) (.node 814488210 ⟨3,4,false,p654,b654⟩ (.node 814293729 ⟨3,4,false,p653,b653⟩ .empty .empty) (.node 814682691 ⟨3,4,false,p655,b655⟩ .empty .empty))) (.node 816044058 ⟨3,4,false,p788,b788⟩ (.node 815460615 ⟨3,4,false,p786,b786⟩ (.node 815266134 ⟨3,4,false,p785,b785⟩ .empty .empty) (.node 815655096 ⟨3,4,false,p787,b787⟩ .empty .empty)) (.node 816433020 ⟨3,4,false,p790,b790⟩ (.node 816238539 ⟨3,4,false,p789,b789⟩ .empty .empty) (.node 816627501 ⟨3,4,false,p791,b791⟩ .empty .empty))))
theorem b647 : SubtreeBound4 4 4 false p647 :=
  checkPartition4_sound d647 _ _ _ _ (by decide +kernel)
noncomputable def p793 : PartialMachine 4 := unpackPartial4 1070036244
noncomputable def d793 : SubtreeDB4 := (.node 1070147376 ⟨3,4,false,p1314,b1314⟩ (.node 1070101071 ⟨3,4,false,p1118,b1118⟩ (.node 1070073288 ⟨3,4,false,p972,b972⟩ (.node 1070064027 ⟨3,4,false,p939,b939⟩ (.node 1070054766 ⟨3,4,false,p794,b794⟩ .empty .empty) .empty) (.node 1070082549 ⟨3,4,false,p973,b973⟩ .empty .empty)) (.node 1070119593 ⟨3,4,false,p1232,b1232⟩ (.node 1070110332 ⟨3,4,false,p1119,b1119⟩ .empty .empty) (.node 1070128854 ⟨3,4,false,p1313,b1313⟩ .empty .empty))) (.node 1070193681 ⟨3,4,false,p1766,b1766⟩ (.node 1070165898 ⟨3,4,false,p1492,b1492⟩ (.node 1070156637 ⟨3,4,false,p1427,b1427⟩ .empty .empty) (.node 1070175159 ⟨3,4,false,p1637,b1637⟩ .empty .empty)) (.node 1070212203 ⟨3,4,false,p1768,b1768⟩ (.node 1070202942 ⟨3,4,false,p1767,b1767⟩ .empty .empty) (.node 1070221464 ⟨3,4,false,p1881,b1881⟩ .empty .empty))))
theorem b793 : SubtreeBound4 4 4 false p793 :=
  checkPartition4_sound d793 _ _ _ _ (by decide +kernel)
noncomputable def p2042 : PartialMachine 4 := unpackPartial4 1155802365
noncomputable def d2042 : SubtreeDB4 := (.node 1158136137 ⟨3,4,false,p2195,b2195⟩ (.node 1157163732 ⟨3,4,false,p2047,b2047⟩ (.node 1156580289 ⟨3,4,false,p2045,b2045⟩ (.node 1156385808 ⟨3,4,false,p2044,b2044⟩ (.node 1156191327 ⟨3,4,false,p2043,b2043⟩ .empty .empty) .empty) (.node 1156774770 ⟨3,4,false,p2046,b2046⟩ .empty .empty)) (.node 1157552694 ⟨3,4,false,p2193,b2193⟩ (.node 1157358213 ⟨3,4,false,p2192,b2192⟩ .empty .empty) (.node 1157747175 ⟨3,4,false,p2194,b2194⟩ .empty .empty))) (.node 1159108542 ⟨3,4,false,p2391,b2391⟩ (.node 1158525099 ⟨3,4,false,p2389,b2389⟩ (.node 1158330618 ⟨3,4,false,p2388,b2388⟩ .empty .empty) (.node 1158719580 ⟨3,4,false,p2390,b2390⟩ .empty .empty)) (.node 1159497504 ⟨3,4,false,p2553,b2553⟩ (.node 1159303023 ⟨3,4,false,p2552,b2552⟩ .empty .empty) (.node 1159691985 ⟨3,4,false,p2698,b2698⟩ .empty .empty))))
theorem b2042 : SubtreeBound4 4 4 false p2042 :=
  checkPartition4_sound d2042 _ _ _ _ (by decide +kernel)
noncomputable def p2843 : PartialMachine 4 := unpackPartial4 1241568486
noncomputable def d2843 : SubtreeDB4 := (.node 1243902258 ⟨3,4,false,p2996,b2996⟩ (.node 1242929853 ⟨3,4,false,p2848,b2848⟩ (.node 1242346410 ⟨3,4,false,p2846,b2846⟩ (.node 1242151929 ⟨3,4,false,p2845,b2845⟩ (.node 1241957448 ⟨3,4,false,p2844,b2844⟩ .empty .empty) .empty) (.node 1242540891 ⟨3,4,false,p2847,b2847⟩ .empty .empty)) (.node 1243318815 ⟨3,4,false,p2962,b2962⟩ (.node 1243124334 ⟨3,4,false,p2913,b2913⟩ .empty .empty) (.node 1243513296 ⟨3,4,false,p2963,b2963⟩ .empty .empty))) (.node 1244874663 ⟨3,4,false,p3208,b3208⟩ (.node 1244291220 ⟨3,4,false,p3206,b3206⟩ (.node 1244096739 ⟨3,4,false,p3205,b3205⟩ .empty .empty) (.node 1244485701 ⟨3,4,false,p3207,b3207⟩ .empty .empty)) (.node 1245263625 ⟨3,4,false,p3450,b3450⟩ (.node 1245069144 ⟨3,4,false,p3337,b3337⟩ .empty .empty) (.node 1245458106 ⟨3,4,false,p3451,b3451⟩ .empty .empty))))
theorem b2843 : SubtreeBound4 4 4 false p2843 :=
  checkPartition4_sound d2843 _ _ _ _ (by decide +kernel)
noncomputable def p3535 : PartialMachine 4 := unpackPartial4 1670399091
noncomputable def d3535 : SubtreeDB4 := (.node 1672732863 ⟨3,4,false,p3640,b3640⟩ (.node 1671760458 ⟨3,4,false,p3636,b3636⟩ (.node 1671177015 ⟨3,4,false,p3602,b3602⟩ (.node 1670982534 ⟨3,4,false,p3569,b3569⟩ (.node 1670788053 ⟨3,4,false,p3536,b3536⟩ .empty .empty) .empty) (.node 1671371496 ⟨3,4,false,p3603,b3603⟩ .empty .empty)) (.node 1672149420 ⟨3,4,false,p3638,b3638⟩ (.node 1671954939 ⟨3,4,false,p3637,b3637⟩ .empty .empty) (.node 1672343901 ⟨3,4,false,p3639,b3639⟩ .empty .empty))) (.node 1673705268 ⟨3,4,false,p4060,b4060⟩ (.node 1673121825 ⟨3,4,false,p3930,b3930⟩ (.node 1672927344 ⟨3,4,false,p3817,b3817⟩ .empty .empty) (.node 1673316306 ⟨3,4,false,p3963,b3963⟩ .empty .empty)) (.node 1674094230 ⟨3,4,false,p4062,b4062⟩ (.node 1673899749 ⟨3,4,false,p4061,b4061⟩ .empty .empty) (.node 1674288711 ⟨3,4,false,p4063,b4063⟩ .empty .empty))))
theorem b3535 : SubtreeBound4 4 4 false p3535 :=
  checkPartition4_sound d3535 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part116
