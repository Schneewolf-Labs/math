import SchneewolfMath.BusyBeaver.BB4.Part173Join000
import SchneewolfMath.BusyBeaver.BB4.Part173Join001
import SchneewolfMath.BusyBeaver.BB4.Part173Tree000
import SchneewolfMath.BusyBeaver.BB4.Part173Tree001
import SchneewolfMath.BusyBeaver.BB4.Part173Tree002
import SchneewolfMath.BusyBeaver.BB4.Part173Tree003
import SchneewolfMath.BusyBeaver.BB4.Part173Tree004
import SchneewolfMath.BusyBeaver.BB4.Part173Tree005
import SchneewolfMath.BusyBeaver.BB4.Part173Tree006
import SchneewolfMath.BusyBeaver.BB4.Part173Tree007
import SchneewolfMath.BusyBeaver.BB4.Part173Tree008
import SchneewolfMath.BusyBeaver.BB4.Part173Tree009
import SchneewolfMath.BusyBeaver.BB4.Part173Tree010
import SchneewolfMath.BusyBeaver.BB4.Part173Tree011
import SchneewolfMath.BusyBeaver.BB4.Part173Tree012
import SchneewolfMath.BusyBeaver.BB4.Part173Tree013
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part173
noncomputable def p4 : PartialMachine 4 := unpackPartial4 37735506
noncomputable def d4 : SubtreeDB4 := (.node 1066928958 ⟨3,4,false,p13,b13⟩ (.node 638098353 ⟨3,4,false,p9,b9⟩ (.node 380799990 ⟨3,4,false,p7,b7⟩ (.node 295033869 ⟨3,4,false,p6,b6⟩ (.node 209267748 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 466566111 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 809630595 ⟨3,4,false,p11,b11⟩ (.node 723864474 ⟨3,4,false,p10,b10⟩ .empty .empty) (.node 895396716 ⟨3,4,false,p12,b12⟩ .empty .empty))) (.node 1495759563 ⟨3,4,false,p161,b161⟩ (.node 1238461200 ⟨3,4,false,p159,b159⟩ (.node 1152695079 ⟨3,4,false,p158,b158⟩ .empty .empty) (.node 1324227321 ⟨3,4,false,p160,b160⟩ .empty .empty)) (.node 1667291805 ⟨3,4,false,p163,b163⟩ (.node 1581525684 ⟨3,4,false,p162,b162⟩ .empty .empty) (.node 1753057926 ⟨3,4,false,p196,b196⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p198 : PartialMachine 4 := unpackPartial4 38318949
noncomputable def d198 : SubtreeDB4 := (.node 38430081 ⟨3,3,false,p271,b271⟩ (.node 38383776 ⟨3,3,false,p235,b235⟩ (.node 38355993 ⟨3,3,false,p201,b201⟩ (.node 38346732 ⟨3,3,false,p200,b200⟩ (.node 38337471 ⟨3,3,false,p199,b199⟩ .empty .empty) .empty) (.node 38365254 ⟨3,4,false,p202,b202⟩ .empty .empty)) (.node 38402298 ⟨3,3,false,p237,b237⟩ (.node 38393037 ⟨3,3,false,p236,b236⟩ .empty .empty) (.node 38411559 ⟨3,4,false,p238,b238⟩ .empty .empty))) (.node 38476386 ⟨3,3,false,p467,b467⟩ (.node 38448603 ⟨3,3,false,p353,b353⟩ (.node 38439342 ⟨3,3,false,p352,b352⟩ .empty .empty) (.node 38457864 ⟨3,4,false,p354,b354⟩ .empty .empty)) (.node 38494908 ⟨3,3,false,p469,b469⟩ (.node 38485647 ⟨3,3,false,p468,b468⟩ .empty .empty) (.node 38504169 ⟨3,4,false,p470,b470⟩ .empty .empty))))
theorem b198 : SubtreeBound4 4 3 false p198 :=
  checkPartition4_sound d198 _ _ _ _ (by decide +kernel)
noncomputable def p568 : PartialMachine 4 := unpackPartial4 38707911
noncomputable def d568 : SubtreeDB4 := (.node 1067901363 ⟨3,4,false,p673,b673⟩ (.node 639070758 ⟨3,4,false,p621,b621⟩ (.node 381772395 ⟨3,4,false,p619,b619⟩ (.node 296006274 ⟨3,4,false,p570,b570⟩ (.node 210240153 ⟨3,4,false,p569,b569⟩ .empty .empty) .empty) (.node 467538516 ⟨3,4,false,p620,b620⟩ .empty .empty)) (.node 810603000 ⟨3,4,false,p671,b671⟩ (.node 724836879 ⟨3,4,false,p622,b622⟩ .empty .empty) (.node 896369121 ⟨3,4,false,p672,b672⟩ .empty .empty))) (.node 1496731968 ⟨3,4,false,p965,b965⟩ (.node 1239433605 ⟨3,4,false,p931,b931⟩ (.node 1153667484 ⟨3,4,false,p818,b818⟩ .empty .empty) (.node 1325199726 ⟨3,4,false,p964,b964⟩ .empty .empty)) (.node 1668264210 ⟨3,4,false,p967,b967⟩ (.node 1582498089 ⟨3,4,false,p966,b966⟩ .empty .empty) (.node 1754030331 ⟨3,4,false,p968,b968⟩ .empty .empty))))
theorem b568 : SubtreeBound4 4 4 false p568 :=
  checkPartition4_sound d568 _ _ _ _ (by decide +kernel)
noncomputable def p969 : PartialMachine 4 := unpackPartial4 39096873
noncomputable def d969 : SubtreeDB4 := (.node 39208005 ⟨3,3,false,p1346,b1346⟩ (.node 39161700 ⟨3,3,false,p1150,b1150⟩ (.node 39133917 ⟨3,3,false,p1052,b1052⟩ (.node 39124656 ⟨3,3,false,p1051,b1051⟩ (.node 39115395 ⟨3,3,false,p970,b970⟩ .empty .empty) .empty) (.node 39143178 ⟨3,4,false,p1053,b1053⟩ .empty .empty)) (.node 39180222 ⟨3,3,false,p1232,b1232⟩ (.node 39170961 ⟨3,3,false,p1151,b1151⟩ .empty .empty) (.node 39189483 ⟨3,4,false,p1233,b1233⟩ .empty .empty))) (.node 39254310 ⟨3,3,false,p1558,b1558⟩ (.node 39226527 ⟨3,3,false,p1428,b1428⟩ (.node 39217266 ⟨3,3,false,p1427,b1427⟩ .empty .empty) (.node 39235788 ⟨3,4,false,p1429,b1429⟩ .empty .empty)) (.node 39272832 ⟨3,3,false,p1560,b1560⟩ (.node 39263571 ⟨3,3,false,p1559,b1559⟩ .empty .empty) (.node 39282093 ⟨3,4,false,p1641,b1641⟩ .empty .empty))))
theorem b969 : SubtreeBound4 4 3 false p969 :=
  checkPartition4_sound d969 _ _ _ _ (by decide +kernel)
noncomputable def p1772 : PartialMachine 4 := unpackPartial4 39680316
noncomputable def d1772 : SubtreeDB4 := (.node 1068873768 ⟨3,4,false,p1973,b1973⟩ (.node 640043163 ⟨3,4,false,p1777,b1777⟩ (.node 382744800 ⟨3,4,false,p1775,b1775⟩ (.node 296978679 ⟨3,4,false,p1774,b1774⟩ (.node 211212558 ⟨3,4,false,p1773,b1773⟩ .empty .empty) .empty) (.node 468510921 ⟨3,4,false,p1776,b1776⟩ .empty .empty)) (.node 811575405 ⟨3,4,false,p1923,b1923⟩ (.node 725809284 ⟨3,4,false,p1842,b1842⟩ .empty .empty) (.node 897341526 ⟨3,4,false,p1924,b1924⟩ .empty .empty))) (.node 1497704373 ⟨3,4,false,p2153,b2153⟩ (.node 1240406010 ⟨3,4,false,p2151,b2151⟩ (.node 1154639889 ⟨3,4,false,p2150,b2150⟩ .empty .empty) (.node 1326172131 ⟨3,4,false,p2152,b2152⟩ .empty .empty)) (.node 1669236615 ⟨3,4,false,p2395,b2395⟩ (.node 1583470494 ⟨3,4,false,p2282,b2282⟩ .empty .empty) (.node 1755002736 ⟨3,4,false,p2396,b2396⟩ .empty .empty))))
theorem b1772 : SubtreeBound4 4 4 false p1772 :=
  checkPartition4_sound d1772 _ _ _ _ (by decide +kernel)
noncomputable def p2496 : PartialMachine 4 := unpackPartial4 40652721
noncomputable def d2496 : SubtreeDB4 := (.node 1069846173 ⟨3,4,false,p2905,b2905⟩ (.node 641015568 ⟨3,4,false,p2805,b2805⟩ (.node 383717205 ⟨3,4,false,p2739,b2739⟩ (.node 297951084 ⟨3,4,false,p2594,b2594⟩ (.node 212184963 ⟨3,4,false,p2497,b2497⟩ .empty .empty) .empty) (.node 469483326 ⟨3,4,false,p2740,b2740⟩ .empty .empty)) (.node 812547810 ⟨3,4,false,p2903,b2903⟩ (.node 726781689 ⟨3,4,false,p2806,b2806⟩ .empty .empty) (.node 898313931 ⟨3,4,false,p2904,b2904⟩ .empty .empty))) (.node 1498676778 ⟨3,4,false,p3405,b3405⟩ (.node 1241378415 ⟨3,4,false,p3275,b3275⟩ (.node 1155612294 ⟨3,4,false,p3082,b3082⟩ .empty .empty) (.node 1327144536 ⟨3,4,false,p3276,b3276⟩ .empty .empty)) (.node 1670209020 ⟨3,4,false,p3407,b3407⟩ (.node 1584442899 ⟨3,4,false,p3406,b3406⟩ .empty .empty) (.node 1755975141 ⟨3,4,false,p3408,b3408⟩ .empty .empty))))
theorem b2496 : SubtreeBound4 4 4 false p2496 :=
  checkPartition4_sound d2496 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part173
