import SchneewolfMath.BusyBeaver.BB4.Part070Join000
import SchneewolfMath.BusyBeaver.BB4.Part070Join001
import SchneewolfMath.BusyBeaver.BB4.Part070Tree000
import SchneewolfMath.BusyBeaver.BB4.Part070Tree001
import SchneewolfMath.BusyBeaver.BB4.Part070Tree002
import SchneewolfMath.BusyBeaver.BB4.Part070Tree003
import SchneewolfMath.BusyBeaver.BB4.Part070Tree004
import SchneewolfMath.BusyBeaver.BB4.Part070Tree005
import SchneewolfMath.BusyBeaver.BB4.Part070Tree006
import SchneewolfMath.BusyBeaver.BB4.Part070Tree007
import SchneewolfMath.BusyBeaver.BB4.Part070Tree009
import SchneewolfMath.BusyBeaver.BB4.Part070Tree010
import SchneewolfMath.BusyBeaver.BB4.Part070Tree012
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part070
noncomputable def p4 : PartialMachine 4 := unpackPartial4 21206816
noncomputable def d4 : SubtreeDB4 := (.node 1050400268 ⟨3,4,false,p13,b13⟩ (.node 621569663 ⟨3,4,false,p9,b9⟩ (.node 364271300 ⟨3,4,false,p7,b7⟩ (.node 278505179 ⟨3,4,false,p6,b6⟩ (.node 192739058 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 450037421 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 793101905 ⟨3,4,false,p11,b11⟩ (.node 707335784 ⟨3,4,false,p10,b10⟩ .empty .empty) (.node 878868026 ⟨3,4,false,p12,b12⟩ .empty .empty))) (.node 1479230873 ⟨3,4,false,p161,b161⟩ (.node 1221932510 ⟨3,4,false,p159,b159⟩ (.node 1136166389 ⟨3,4,false,p94,b94⟩ .empty .empty) (.node 1307698631 ⟨3,4,false,p160,b160⟩ .empty .empty)) (.node 1650763115 ⟨3,4,false,p211,b211⟩ (.node 1564996994 ⟨3,4,false,p162,b162⟩ .empty .empty) (.node 1736529236 ⟨3,4,false,p212,b212⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p216 : PartialMachine 4 := unpackPartial4 41627321
noncomputable def d216 : SubtreeDB4 := (.node 1070820773 ⟨3,4,false,p225,b225⟩ (.node 641990168 ⟨3,4,false,p221,b221⟩ (.node 384691805 ⟨3,4,false,p219,b219⟩ (.node 298925684 ⟨3,4,false,p218,b218⟩ (.node 213159563 ⟨3,4,false,p217,b217⟩ .empty .empty) .empty) (.node 470457926 ⟨3,4,false,p220,b220⟩ .empty .empty)) (.node 813522410 ⟨3,4,false,p223,b223⟩ (.node 727756289 ⟨3,4,false,p222,b222⟩ .empty .empty) (.node 899288531 ⟨3,4,false,p224,b224⟩ .empty .empty))) (.node 1499651378 ⟨3,4,false,p261,b261⟩ (.node 1242353015 ⟨3,4,false,p259,b259⟩ (.node 1156586894 ⟨3,4,false,p258,b258⟩ .empty .empty) (.node 1328119136 ⟨3,4,false,p260,b260⟩ .empty .empty)) (.node 1671183620 ⟨3,4,false,p263,b263⟩ (.node 1585417499 ⟨3,4,false,p262,b262⟩ .empty .empty) (.node 1756949741 ⟨3,4,false,p264,b264⟩ .empty .empty))))
theorem b216 : SubtreeBound4 4 4 false p216 :=
  checkPartition4_sound d216 _ _ _ _ (by decide +kernel)
noncomputable def p265 : PartialMachine 4 := unpackPartial4 49795523
noncomputable def d265 : SubtreeDB4 := (.node 49906655 ⟨3,3,false,p370,b370⟩ (.node 49860350 ⟨3,3,false,p318,b318⟩ (.node 49832567 ⟨3,3,false,p268,b268⟩ (.node 49823306 ⟨3,3,false,p267,b267⟩ (.node 49814045 ⟨3,3,false,p266,b266⟩ .empty .empty) .empty) (.node 49841828 ⟨3,4,false,p269,b269⟩ .empty .empty)) (.node 49878872 ⟨3,3,false,p320,b320⟩ (.node 49869611 ⟨3,3,false,p319,b319⟩ .empty .empty) (.node 49888133 ⟨3,4,false,p321,b321⟩ .empty .empty))) (.node 49952960 ⟨3,3,false,p598,b598⟩ (.node 49925177 ⟨3,3,false,p452,b452⟩ (.node 49915916 ⟨3,3,false,p371,b371⟩ .empty .empty) (.node 49934438 ⟨3,4,false,p453,b453⟩ .empty .empty)) (.node 49971482 ⟨3,3,false,p680,b680⟩ (.node 49962221 ⟨3,3,false,p599,b599⟩ .empty .empty) (.node 49980743 ⟨3,4,false,p681,b681⟩ .empty .empty))))
theorem b265 : SubtreeBound4 4 3 false p265 :=
  checkPartition4_sound d265 _ _ _ _ (by decide +kernel)
noncomputable def p826 : PartialMachine 4 := unpackPartial4 53879624
noncomputable def d826 : SubtreeDB4 := (.node 53990756 ⟨3,3,false,p1091,b1091⟩ (.node 53944451 ⟨3,3,false,p911,b911⟩ (.node 53916668 ⟨3,3,false,p829,b829⟩ (.node 53907407 ⟨3,3,false,p828,b828⟩ (.node 53898146 ⟨3,3,false,p827,b827⟩ .empty .empty) .empty) (.node 53925929 ⟨3,4,false,p830,b830⟩ .empty .empty)) (.node 53962973 ⟨3,3,false,p993,b993⟩ (.node 53953712 ⟨3,3,false,p992,b992⟩ .empty .empty) (.node 53972234 ⟨3,4,false,p994,b994⟩ .empty .empty))) (.node 54037061 ⟨3,3,false,p1191,b1191⟩ (.node 54009278 ⟨3,3,false,p1093,b1093⟩ (.node 54000017 ⟨3,3,false,p1092,b1092⟩ .empty .empty) (.node 54018539 ⟨3,4,false,p1094,b1094⟩ .empty .empty)) (.node 54055583 ⟨3,3,false,p1273,b1273⟩ (.node 54046322 ⟨3,3,false,p1272,b1272⟩ .empty .empty) (.node 54064844 ⟨3,4,false,p1274,b1274⟩ .empty .empty))))
theorem b826 : SubtreeBound4 4 3 false p826 :=
  checkPartition4_sound d826 _ _ _ _ (by decide +kernel)
noncomputable def p1404 : PartialMachine 4 := unpackPartial4 62047826
noncomputable def d1404 : SubtreeDB4 := (.node 1091241278 ⟨3,4,false,p1685,b1685⟩ (.node 662410673 ⟨3,4,false,p1521,b1521⟩ (.node 405112310 ⟨3,4,false,p1519,b1519⟩ (.node 319346189 ⟨3,4,false,p1518,b1518⟩ (.node 233580068 ⟨3,4,false,p1405,b1405⟩ .empty .empty) .empty) (.node 490878431 ⟨3,4,false,p1520,b1520⟩ .empty .empty)) (.node 833942915 ⟨3,4,false,p1635,b1635⟩ (.node 748176794 ⟨3,4,false,p1586,b1586⟩ .empty .empty) (.node 919709036 ⟨3,4,false,p1636,b1636⟩ .empty .empty))) (.node 1520071883 ⟨3,4,false,p1945,b1945⟩ (.node 1262773520 ⟨3,4,false,p1943,b1943⟩ (.node 1177007399 ⟨3,4,false,p1830,b1830⟩ .empty .empty) (.node 1348539641 ⟨3,4,false,p1944,b1944⟩ .empty .empty)) (.node 1691604125 ⟨3,4,false,p2235,b2235⟩ (.node 1605838004 ⟨3,4,false,p2074,b2074⟩ .empty .empty) (.node 1777370246 ⟨3,4,false,p2332,b2332⟩ .empty .empty))))
theorem b1404 : SubtreeBound4 4 4 false p1404 :=
  checkPartition4_sound d1404 _ _ _ _ (by decide +kernel)
noncomputable def p2432 : PartialMachine 4 := unpackPartial4 82468331
noncomputable def d2432 : SubtreeDB4 := (.node 1111661783 ⟨3,4,false,p2585,b2585⟩ (.node 682831178 ⟨3,4,false,p2581,b2581⟩ (.node 425532815 ⟨3,4,false,p2531,b2531⟩ (.node 339766694 ⟨3,4,false,p2498,b2498⟩ (.node 254000573 ⟨3,4,false,p2433,b2433⟩ .empty .empty) .empty) (.node 511298936 ⟨3,4,false,p2532,b2532⟩ .empty .empty)) (.node 854363420 ⟨3,4,false,p2583,b2583⟩ (.node 768597299 ⟨3,4,false,p2582,b2582⟩ .empty .empty) (.node 940129541 ⟨3,4,false,p2584,b2584⟩ .empty .empty))) (.node 1540492388 ⟨3,4,false,p3101,b3101⟩ (.node 1283194025 ⟨3,4,false,p2891,b2891⟩ (.node 1197427904 ⟨3,4,false,p2746,b2746⟩ .empty .empty) (.node 1368960146 ⟨3,4,false,p2972,b2972⟩ .empty .empty)) (.node 1712024630 ⟨3,4,false,p3103,b3103⟩ (.node 1626258509 ⟨3,4,false,p3102,b3102⟩ .empty .empty) (.node 1797790751 ⟨3,4,false,p3104,b3104⟩ .empty .empty))))
theorem b2432 : SubtreeBound4 4 4 false p2432 :=
  checkPartition4_sound d2432 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part070
