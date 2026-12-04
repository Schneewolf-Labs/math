import SchneewolfMath.BusyBeaver.BB4.Part090Join000
import SchneewolfMath.BusyBeaver.BB4.Part090Join001
import SchneewolfMath.BusyBeaver.BB4.Part090Tree000
import SchneewolfMath.BusyBeaver.BB4.Part090Tree001
import SchneewolfMath.BusyBeaver.BB4.Part090Tree002
import SchneewolfMath.BusyBeaver.BB4.Part090Tree003
import SchneewolfMath.BusyBeaver.BB4.Part090Tree004
import SchneewolfMath.BusyBeaver.BB4.Part090Tree005
import SchneewolfMath.BusyBeaver.BB4.Part090Tree006
import SchneewolfMath.BusyBeaver.BB4.Part090Tree008
import SchneewolfMath.BusyBeaver.BB4.Part090Tree011
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part090
noncomputable def p4 : PartialMachine 4 := unpackPartial4 973494
noncomputable def d4 : SubtreeDB4 := (.node 1030166946 ⟨3,4,false,p13,b13⟩ (.node 601336341 ⟨3,4,false,p9,b9⟩ (.node 344037978 ⟨3,4,false,p7,b7⟩ (.node 258271857 ⟨3,4,false,p6,b6⟩ (.node 172505736 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 429804099 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 772868583 ⟨3,4,false,p11,b11⟩ (.node 687102462 ⟨3,4,false,p10,b10⟩ .empty .empty) (.node 858634704 ⟨3,4,false,p12,b12⟩ .empty .empty))) (.node 1458997551 ⟨3,4,false,p209,b209⟩ (.node 1201699188 ⟨3,4,false,p207,b207⟩ (.node 1115933067 ⟨3,4,false,p206,b206⟩ .empty .empty) (.node 1287465309 ⟨3,4,false,p208,b208⟩ .empty .empty)) (.node 1630529793 ⟨3,4,false,p211,b211⟩ (.node 1544763672 ⟨3,4,false,p210,b210⟩ .empty .empty) (.node 1716295914 ⟨3,4,false,p260,b260⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p264 : PartialMachine 4 := unpackPartial4 1945899
noncomputable def d264 : SubtreeDB4 := (.node 1031139351 ⟨3,4,false,p273,b273⟩ (.node 602308746 ⟨3,4,false,p269,b269⟩ (.node 345010383 ⟨3,4,false,p267,b267⟩ (.node 259244262 ⟨3,4,false,p266,b266⟩ (.node 173478141 ⟨3,4,false,p265,b265⟩ .empty .empty) .empty) (.node 430776504 ⟨3,4,false,p268,b268⟩ .empty .empty)) (.node 773840988 ⟨3,4,false,p271,b271⟩ (.node 688074867 ⟨3,4,false,p270,b270⟩ .empty .empty) (.node 859607109 ⟨3,4,false,p272,b272⟩ .empty .empty))) (.node 1459969956 ⟨3,4,false,p501,b501⟩ (.node 1202671593 ⟨3,4,false,p451,b451⟩ (.node 1116905472 ⟨3,4,false,p402,b402⟩ .empty .empty) (.node 1288437714 ⟨3,4,false,p500,b500⟩ .empty .empty)) (.node 1631502198 ⟨3,4,false,p503,b503⟩ (.node 1545736077 ⟨3,4,false,p502,b502⟩ .empty .empty) (.node 1717268319 ⟨3,4,false,p504,b504⟩ .empty .empty))))
theorem b264 : SubtreeBound4 4 4 false p264 :=
  checkPartition4_sound d264 _ _ _ _ (by decide +kernel)
noncomputable def p505 : PartialMachine 4 := unpackPartial4 2334861
noncomputable def d505 : SubtreeDB4 := (.node 2445993 ⟨3,3,false,p802,b802⟩ (.node 2399688 ⟨3,3,false,p686,b686⟩ (.node 2371905 ⟨3,3,false,p508,b508⟩ (.node 2362644 ⟨3,3,false,p507,b507⟩ (.node 2353383 ⟨3,3,false,p506,b506⟩ .empty .empty) .empty) (.node 2381166 ⟨3,4,false,p589,b589⟩ .empty .empty)) (.node 2418210 ⟨3,3,false,p688,b688⟩ (.node 2408949 ⟨3,3,false,p687,b687⟩ .empty .empty) (.node 2427471 ⟨3,4,false,p689,b689⟩ .empty .empty))) (.node 2492298 ⟨3,3,false,p1094,b1094⟩ (.node 2464515 ⟨3,3,false,p884,b884⟩ (.node 2455254 ⟨3,3,false,p883,b883⟩ .empty .empty) (.node 2473776 ⟨3,4,false,p965,b965⟩ .empty .empty)) (.node 2510820 ⟨3,3,false,p1096,b1096⟩ (.node 2501559 ⟨3,3,false,p1095,b1095⟩ .empty .empty) (.node 2520081 ⟨3,4,false,p1177,b1177⟩ .empty .empty))))
theorem b505 : SubtreeBound4 4 3 false p505 :=
  checkPartition4_sound d505 _ _ _ _ (by decide +kernel)
noncomputable def p1308 : PartialMachine 4 := unpackPartial4 2918304
noncomputable def d1308 : SubtreeDB4 := (.node 1032111756 ⟨3,4,false,p1461,b1461⟩ (.node 603281151 ⟨3,4,false,p1313,b1313⟩ (.node 345982788 ⟨3,4,false,p1311,b1311⟩ (.node 260216667 ⟨3,4,false,p1310,b1310⟩ (.node 174450546 ⟨3,4,false,p1309,b1309⟩ .empty .empty) .empty) (.node 431748909 ⟨3,4,false,p1312,b1312⟩ .empty .empty)) (.node 774813393 ⟨3,4,false,p1363,b1363⟩ (.node 689047272 ⟨3,4,false,p1314,b1314⟩ .empty .empty) (.node 860579514 ⟨3,4,false,p1412,b1412⟩ .empty .empty))) (.node 1460942361 ⟨3,4,false,p1657,b1657⟩ (.node 1203643998 ⟨3,4,false,p1655,b1655⟩ (.node 1117877877 ⟨3,4,false,p1654,b1654⟩ .empty .empty) (.node 1289410119 ⟨3,4,false,p1656,b1656⟩ .empty .empty)) (.node 1632474603 ⟨3,4,false,p1771,b1771⟩ (.node 1546708482 ⟨3,4,false,p1658,b1658⟩ .empty .empty) (.node 1718240724 ⟨3,4,false,p1916,b1916⟩ .empty .empty))))
theorem b1308 : SubtreeBound4 4 4 false p1308 :=
  checkPartition4_sound d1308 _ _ _ _ (by decide +kernel)
noncomputable def p2032 : PartialMachine 4 := unpackPartial4 3890709
noncomputable def d2032 : SubtreeDB4 := (.node 1033084161 ⟨3,4,false,p2233,b2233⟩ (.node 604253556 ⟨3,4,false,p2229,b2229⟩ (.node 346955193 ⟨3,4,false,p2099,b2099⟩ (.node 261189072 ⟨3,4,false,p2034,b2034⟩ (.node 175422951 ⟨3,4,false,p2033,b2033⟩ .empty .empty) .empty) (.node 432721314 ⟨3,4,false,p2164,b2164⟩ .empty .empty)) (.node 775785798 ⟨3,4,false,p2231,b2231⟩ (.node 690019677 ⟨3,4,false,p2230,b2230⟩ .empty .empty) (.node 861551919 ⟨3,4,false,p2232,b2232⟩ .empty .empty))) (.node 1461914766 ⟨3,4,false,p2829,b2829⟩ (.node 1204616403 ⟨3,4,false,p2523,b2523⟩ (.node 1118850282 ⟨3,4,false,p2346,b2346⟩ .empty .empty) (.node 1290382524 ⟨3,4,false,p2700,b2700⟩ .empty .empty)) (.node 1633447008 ⟨3,4,false,p2831,b2831⟩ (.node 1547680887 ⟨3,4,false,p2830,b2830⟩ .empty .empty) (.node 1719213129 ⟨3,4,false,p2832,b2832⟩ .empty .empty))))
theorem b2032 : SubtreeBound4 4 4 false p2032 :=
  checkPartition4_sound d2032 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part090
