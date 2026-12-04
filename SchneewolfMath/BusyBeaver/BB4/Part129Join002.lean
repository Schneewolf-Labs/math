import SchneewolfMath.BusyBeaver.BB4.Part129Join000
import SchneewolfMath.BusyBeaver.BB4.Part129Join001
import SchneewolfMath.BusyBeaver.BB4.Part129Tree000
import SchneewolfMath.BusyBeaver.BB4.Part129Tree001
import SchneewolfMath.BusyBeaver.BB4.Part129Tree002
import SchneewolfMath.BusyBeaver.BB4.Part129Tree005
import SchneewolfMath.BusyBeaver.BB4.Part129Tree006
import SchneewolfMath.BusyBeaver.BB4.Part129Tree009
import SchneewolfMath.BusyBeaver.BB4.Part129Tree011
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part129
noncomputable def p4 : PartialMachine 4 := unpackPartial4 21202416
noncomputable def d4 : SubtreeDB4 := (.node 1050395868 ⟨3,4,false,p13,b13⟩ (.node 621565263 ⟨3,4,false,p9,b9⟩ (.node 364266900 ⟨3,4,false,p7,b7⟩ (.node 278500779 ⟨3,4,false,p6,b6⟩ (.node 192734658 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 450033021 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 793097505 ⟨3,4,false,p11,b11⟩ (.node 707331384 ⟨3,4,false,p10,b10⟩ .empty .empty) (.node 878863626 ⟨3,4,false,p12,b12⟩ .empty .empty))) (.node 1479226473 ⟨3,4,false,p177,b177⟩ (.node 1221928110 ⟨3,4,false,p175,b175⟩ (.node 1136161989 ⟨3,4,false,p174,b174⟩ .empty .empty) (.node 1307694231 ⟨3,4,false,p176,b176⟩ .empty .empty)) (.node 1650758715 ⟨3,4,false,p227,b227⟩ (.node 1564992594 ⟨3,4,false,p226,b226⟩ .empty .empty) (.node 1736524836 ⟨3,4,false,p228,b228⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p232 : PartialMachine 4 := unpackPartial4 41622921
noncomputable def d232 : SubtreeDB4 := (.node 1070816373 ⟨3,4,false,p241,b241⟩ (.node 641985768 ⟨3,4,false,p237,b237⟩ (.node 384687405 ⟨3,4,false,p235,b235⟩ (.node 298921284 ⟨3,4,false,p234,b234⟩ (.node 213155163 ⟨3,4,false,p233,b233⟩ .empty .empty) .empty) (.node 470453526 ⟨3,4,false,p236,b236⟩ .empty .empty)) (.node 813518010 ⟨3,4,false,p239,b239⟩ (.node 727751889 ⟨3,4,false,p238,b238⟩ .empty .empty) (.node 899284131 ⟨3,4,false,p240,b240⟩ .empty .empty))) (.node 1499646978 ⟨3,4,false,p373,b373⟩ (.node 1242348615 ⟨3,4,false,p371,b371⟩ (.node 1156582494 ⟨3,4,false,p370,b370⟩ .empty .empty) (.node 1328114736 ⟨3,4,false,p372,b372⟩ .empty .empty)) (.node 1671179220 ⟨3,4,false,p375,b375⟩ (.node 1585413099 ⟨3,4,false,p374,b374⟩ .empty .empty) (.node 1756945341 ⟨3,4,false,p376,b376⟩ .empty .empty))))
theorem b232 : SubtreeBound4 4 4 false p232 :=
  checkPartition4_sound d232 _ _ _ _ (by decide +kernel)
noncomputable def p377 : PartialMachine 4 := unpackPartial4 49791123
noncomputable def d377 : SubtreeDB4 := (.node 49902255 ⟨3,3,false,p642,b642⟩ (.node 49855950 ⟨3,3,false,p558,b558⟩ (.node 49828167 ⟨3,3,false,p460,b460⟩ (.node 49818906 ⟨3,3,false,p459,b459⟩ (.node 49809645 ⟨3,3,false,p378,b378⟩ .empty .empty) .empty) (.node 49837428 ⟨3,4,false,p461,b461⟩ .empty .empty)) (.node 49874472 ⟨3,3,false,p560,b560⟩ (.node 49865211 ⟨3,3,false,p559,b559⟩ .empty .empty) (.node 49883733 ⟨3,4,false,p561,b561⟩ .empty .empty))) (.node 49948560 ⟨3,3,false,p886,b886⟩ (.node 49920777 ⟨3,3,false,p724,b724⟩ (.node 49911516 ⟨3,3,false,p723,b723⟩ .empty .empty) (.node 49930038 ⟨3,4,false,p725,b725⟩ .empty .empty)) (.node 49967082 ⟨3,3,false,p1048,b1048⟩ (.node 49957821 ⟨3,3,false,p967,b967⟩ .empty .empty) (.node 49976343 ⟨3,4,false,p1129,b1129⟩ .empty .empty))))
theorem b377 : SubtreeBound4 4 3 false p377 :=
  checkPartition4_sound d377 _ _ _ _ (by decide +kernel)
noncomputable def p1340 : PartialMachine 4 := unpackPartial4 62043426
noncomputable def d1340 : SubtreeDB4 := (.node 1091236878 ⟨3,4,false,p1557,b1557⟩ (.node 662406273 ⟨3,4,false,p1409,b1409⟩ (.node 405107910 ⟨3,4,false,p1407,b1407⟩ (.node 319341789 ⟨3,4,false,p1406,b1406⟩ (.node 233575668 ⟨3,4,false,p1341,b1341⟩ .empty .empty) .empty) (.node 490874031 ⟨3,4,false,p1408,b1408⟩ .empty .empty)) (.node 833938515 ⟨3,4,false,p1507,b1507⟩ (.node 748172394 ⟨3,4,false,p1458,b1458⟩ .empty .empty) (.node 919704636 ⟨3,4,false,p1508,b1508⟩ .empty .empty))) (.node 1520067483 ⟨3,4,false,p1753,b1753⟩ (.node 1262769120 ⟨3,4,false,p1751,b1751⟩ (.node 1177002999 ⟨3,4,false,p1750,b1750⟩ .empty .empty) (.node 1348535241 ⟨3,4,false,p1752,b1752⟩ .empty .empty)) (.node 1691599725 ⟨3,4,false,p2075,b2075⟩ (.node 1605833604 ⟨3,4,false,p1930,b1930⟩ .empty .empty) (.node 1777365846 ⟨3,4,false,p2188,b2188⟩ .empty .empty))))
theorem b1340 : SubtreeBound4 4 4 false p1340 :=
  checkPartition4_sound d1340 _ _ _ _ (by decide +kernel)
noncomputable def p2304 : PartialMachine 4 := unpackPartial4 82463931
noncomputable def d2304 : SubtreeDB4 := (.node 1111657383 ⟨3,4,false,p2409,b2409⟩ (.node 682826778 ⟨3,4,false,p2405,b2405⟩ (.node 425528415 ⟨3,4,false,p2371,b2371⟩ (.node 339762294 ⟨3,4,false,p2338,b2338⟩ (.node 253996173 ⟨3,4,false,p2305,b2305⟩ .empty .empty) .empty) (.node 511294536 ⟨3,4,false,p2372,b2372⟩ .empty .empty)) (.node 854359020 ⟨3,4,false,p2407,b2407⟩ (.node 768592899 ⟨3,4,false,p2406,b2406⟩ .empty .empty) (.node 940125141 ⟨3,4,false,p2408,b2408⟩ .empty .empty))) (.node 1540487988 ⟨3,4,false,p2877,b2877⟩ (.node 1283189625 ⟨3,4,false,p2683,b2683⟩ (.node 1197423504 ⟨3,4,false,p2554,b2554⟩ .empty .empty) (.node 1368955746 ⟨3,4,false,p2764,b2764⟩ .empty .empty)) (.node 1712020230 ⟨3,4,false,p2879,b2879⟩ (.node 1626254109 ⟨3,4,false,p2878,b2878⟩ .empty .empty) (.node 1797786351 ⟨3,4,false,p2880,b2880⟩ .empty .empty))))
theorem b2304 : SubtreeBound4 4 4 false p2304 :=
  checkPartition4_sound d2304 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part129
