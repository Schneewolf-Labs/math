import SchneewolfMath.BusyBeaver.BB4.Part114Join000
import SchneewolfMath.BusyBeaver.BB4.Part114Join001
import SchneewolfMath.BusyBeaver.BB4.Part114Tree000
import SchneewolfMath.BusyBeaver.BB4.Part114Tree001
import SchneewolfMath.BusyBeaver.BB4.Part114Tree002
import SchneewolfMath.BusyBeaver.BB4.Part114Tree003
import SchneewolfMath.BusyBeaver.BB4.Part114Tree006
import SchneewolfMath.BusyBeaver.BB4.Part114Tree007
import SchneewolfMath.BusyBeaver.BB4.Part114Tree010
import SchneewolfMath.BusyBeaver.BB4.Part114Tree012
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part114
noncomputable def p4 : PartialMachine 4 := unpackPartial4 33646995
noncomputable def d4 : SubtreeDB4 := (.node 1062840447 ⟨3,4,false,p13,b13⟩ (.node 634009842 ⟨3,4,false,p9,b9⟩ (.node 376711479 ⟨3,4,false,p7,b7⟩ (.node 290945358 ⟨3,4,false,p6,b6⟩ (.node 205179237 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 462477600 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 805542084 ⟨3,4,false,p11,b11⟩ (.node 719775963 ⟨3,4,false,p10,b10⟩ .empty .empty) (.node 891308205 ⟨3,4,false,p12,b12⟩ .empty .empty))) (.node 1491671052 ⟨3,4,false,p209,b209⟩ (.node 1234372689 ⟨3,4,false,p207,b207⟩ (.node 1148606568 ⟨3,4,false,p206,b206⟩ .empty .empty) (.node 1320138810 ⟨3,4,false,p208,b208⟩ .empty .empty)) (.node 1663203294 ⟨3,4,false,p275,b275⟩ (.node 1577437173 ⟨3,4,false,p274,b274⟩ .empty .empty) (.node 1748969415 ⟨3,4,false,p308,b308⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p312 : PartialMachine 4 := unpackPartial4 34619400
noncomputable def d312 : SubtreeDB4 := (.node 1063812852 ⟨3,4,false,p321,b321⟩ (.node 634982247 ⟨3,4,false,p317,b317⟩ (.node 377683884 ⟨3,4,false,p315,b315⟩ (.node 291917763 ⟨3,4,false,p314,b314⟩ (.node 206151642 ⟨3,4,false,p313,b313⟩ .empty .empty) .empty) (.node 463450005 ⟨3,4,false,p316,b316⟩ .empty .empty)) (.node 806514489 ⟨3,4,false,p319,b319⟩ (.node 720748368 ⟨3,4,false,p318,b318⟩ .empty .empty) (.node 892280610 ⟨3,4,false,p320,b320⟩ .empty .empty))) (.node 1492643457 ⟨3,4,false,p485,b485⟩ (.node 1235345094 ⟨3,4,false,p435,b435⟩ (.node 1149578973 ⟨3,4,false,p434,b434⟩ .empty .empty) (.node 1321111215 ⟨3,4,false,p484,b484⟩ .empty .empty)) (.node 1664175699 ⟨3,4,false,p487,b487⟩ (.node 1578409578 ⟨3,4,false,p486,b486⟩ .empty .empty) (.node 1749941820 ⟨3,4,false,p488,b488⟩ .empty .empty))))
theorem b312 : SubtreeBound4 4 4 false p312 :=
  checkPartition4_sound d312 _ _ _ _ (by decide +kernel)
noncomputable def p489 : PartialMachine 4 := unpackPartial4 35008362
noncomputable def d489 : SubtreeDB4 := (.node 35119494 ⟨3,3,false,p898,b898⟩ (.node 35073189 ⟨3,3,false,p686,b686⟩ (.node 35045406 ⟨3,3,false,p572,b572⟩ (.node 35036145 ⟨3,3,false,p571,b571⟩ (.node 35026884 ⟨3,3,false,p490,b490⟩ .empty .empty) .empty) (.node 35054667 ⟨3,4,false,p573,b573⟩ .empty .empty)) (.node 35091711 ⟨3,3,false,p768,b768⟩ (.node 35082450 ⟨3,3,false,p687,b687⟩ .empty .empty) (.node 35100972 ⟨3,4,false,p769,b769⟩ .empty .empty))) (.node 35165799 ⟨3,3,false,p1126,b1126⟩ (.node 35138016 ⟨3,3,false,p980,b980⟩ (.node 35128755 ⟨3,3,false,p979,b979⟩ .empty .empty) (.node 35147277 ⟨3,4,false,p981,b981⟩ .empty .empty)) (.node 35184321 ⟨3,3,false,p1288,b1288⟩ (.node 35175060 ⟨3,3,false,p1207,b1207⟩ .empty .empty) (.node 35193582 ⟨3,4,false,p1369,b1369⟩ .empty .empty))))
theorem b489 : SubtreeBound4 4 3 false p489 :=
  checkPartition4_sound d489 _ _ _ _ (by decide +kernel)
noncomputable def p1548 : PartialMachine 4 := unpackPartial4 35591805
noncomputable def d1548 : SubtreeDB4 := (.node 1064785257 ⟨3,4,false,p1749,b1749⟩ (.node 635954652 ⟨3,4,false,p1553,b1553⟩ (.node 378656289 ⟨3,4,false,p1551,b1551⟩ (.node 292890168 ⟨3,4,false,p1550,b1550⟩ (.node 207124047 ⟨3,4,false,p1549,b1549⟩ .empty .empty) .empty) (.node 464422410 ⟨3,4,false,p1552,b1552⟩ .empty .empty)) (.node 807486894 ⟨3,4,false,p1699,b1699⟩ (.node 721720773 ⟨3,4,false,p1618,b1618⟩ .empty .empty) (.node 893253015 ⟨3,4,false,p1700,b1700⟩ .empty .empty))) (.node 1493615862 ⟨3,4,false,p1961,b1961⟩ (.node 1236317499 ⟨3,4,false,p1959,b1959⟩ (.node 1150551378 ⟨3,4,false,p1958,b1958⟩ .empty .empty) (.node 1322083620 ⟨3,4,false,p1960,b1960⟩ .empty .empty)) (.node 1665148104 ⟨3,4,false,p2331,b2331⟩ (.node 1579381983 ⟨3,4,false,p2170,b2170⟩ .empty .empty) (.node 1750914225 ⟨3,4,false,p2460,b2460⟩ .empty .empty))))
theorem b1548 : SubtreeBound4 4 4 false p1548 :=
  checkPartition4_sound d1548 _ _ _ _ (by decide +kernel)
noncomputable def p2608 : PartialMachine 4 := unpackPartial4 36564210
noncomputable def d2608 : SubtreeDB4 := (.node 1065757662 ⟨3,4,false,p2761,b2761⟩ (.node 636927057 ⟨3,4,false,p2757,b2757⟩ (.node 379628694 ⟨3,4,false,p2707,b2707⟩ (.node 293862573 ⟨3,4,false,p2658,b2658⟩ (.node 208096452 ⟨3,4,false,p2609,b2609⟩ .empty .empty) .empty) (.node 465394815 ⟨3,4,false,p2708,b2708⟩ .empty .empty)) (.node 808459299 ⟨3,4,false,p2759,b2759⟩ (.node 722693178 ⟨3,4,false,p2758,b2758⟩ .empty .empty) (.node 894225420 ⟨3,4,false,p2760,b2760⟩ .empty .empty))) (.node 1494588267 ⟨3,4,false,p3229,b3229⟩ (.node 1237289904 ⟨3,4,false,p3019,b3019⟩ (.node 1151523783 ⟨3,4,false,p2906,b2906⟩ .empty .empty) (.node 1323056025 ⟨3,4,false,p3116,b3116⟩ .empty .empty)) (.node 1666120509 ⟨3,4,false,p3231,b3231⟩ (.node 1580354388 ⟨3,4,false,p3230,b3230⟩ .empty .empty) (.node 1751886630 ⟨3,4,false,p3232,b3232⟩ .empty .empty))))
theorem b2608 : SubtreeBound4 4 4 false p2608 :=
  checkPartition4_sound d2608 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part114
