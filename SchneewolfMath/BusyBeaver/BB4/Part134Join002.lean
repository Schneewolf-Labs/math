import SchneewolfMath.BusyBeaver.BB4.Part134Join000
import SchneewolfMath.BusyBeaver.BB4.Part134Join001
import SchneewolfMath.BusyBeaver.BB4.Part134Tree000
import SchneewolfMath.BusyBeaver.BB4.Part134Tree001
import SchneewolfMath.BusyBeaver.BB4.Part134Tree002
import SchneewolfMath.BusyBeaver.BB4.Part134Tree004
import SchneewolfMath.BusyBeaver.BB4.Part134Tree005
import SchneewolfMath.BusyBeaver.BB4.Part134Tree006
import SchneewolfMath.BusyBeaver.BB4.Part134Tree007
import SchneewolfMath.BusyBeaver.BB4.Part134Tree008
import SchneewolfMath.BusyBeaver.BB4.Part134Tree009
import SchneewolfMath.BusyBeaver.BB4.Part134Tree010
import SchneewolfMath.BusyBeaver.BB4.Part134Tree011
import SchneewolfMath.BusyBeaver.BB4.Part134Tree012
import SchneewolfMath.BusyBeaver.BB4.Part134Tree014
import SchneewolfMath.BusyBeaver.BB4.Part134Tree016
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part134
noncomputable def p4 : PartialMachine 4 := unpackPartial4 430779402
noncomputable def d4 : SubtreeDB4 := (.node 22043841894 ⟨3,4,false,p13,b13⟩ (.node 13038399189 ⟨3,4,false,p9,b9⟩ (.node 7635133566 ⟨3,4,false,p7,b7⟩ (.node 5834045025 ⟨3,4,false,p6,b6⟩ (.node 4032956484 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 9436222107 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 16640576271 ⟨3,4,false,p11,b11⟩ (.node 14839487730 ⟨3,4,false,p10,b10⟩ .empty .empty) (.node 18441664812 ⟨3,4,false,p12,b12⟩ .empty .empty))) (.node 31049284599 ⟨3,4,false,p225,b225⟩ (.node 25646018976 ⟨3,4,false,p223,b223⟩ (.node 23844930435 ⟨3,4,false,p174,b174⟩ .empty .empty) (.node 27447107517 ⟨3,4,false,p224,b224⟩ .empty .empty)) (.node 34651461681 ⟨3,4,false,p227,b227⟩ (.node 32850373140 ⟨3,4,false,p226,b226⟩ .empty .empty) (.node 36452550222 ⟨3,4,false,p228,b228⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p233 : PartialMachine 4 := unpackPartial4 1031142249
noncomputable def d233 : SubtreeDB4 := (.node 1031253381 ⟨3,4,false,p530,b530⟩ (.node 1031207076 ⟨3,4,false,p526,b526⟩ (.node 1031179293 ⟨3,4,false,p316,b316⟩ (.node 1031170032 ⟨3,4,false,p315,b315⟩ (.node 1031160771 ⟨3,4,false,p234,b234⟩ .empty .empty) .empty) (.node 1031188554 ⟨3,4,false,p413,b413⟩ .empty .empty)) (.node 1031225598 ⟨3,4,false,p528,b528⟩ (.node 1031216337 ⟨3,4,false,p527,b527⟩ .empty .empty) (.node 1031234859 ⟨3,4,false,p529,b529⟩ .empty .empty))) (.node 1031299686 ⟨3,4,false,p1222,b1222⟩ (.node 1031271903 ⟨3,4,false,p836,b836⟩ (.node 1031262642 ⟨3,4,false,p691,b691⟩ .empty .empty) (.node 1031281164 ⟨3,4,false,p1013,b1013⟩ .empty .empty)) (.node 1031318208 ⟨3,4,false,p1224,b1224⟩ (.node 1031308947 ⟨3,4,false,p1223,b1223⟩ .empty .empty) (.node 1031327469 ⟨3,4,false,p1225,b1225⟩ .empty .empty))))
theorem b233 : SubtreeBound4 4 4 false p233 :=
  checkPartition4_sound d233 _ _ _ _ (by decide +kernel)
noncomputable def p1434 : PartialMachine 4 := unpackPartial4 1116908370
noncomputable def d1434 : SubtreeDB4 := (.node 1165917582 ⟨3,4,false,p1587,b1587⟩ (.node 1145497077 ⟨3,4,false,p1583,b1583⟩ (.node 1133244774 ⟨3,4,false,p1437,b1437⟩ (.node 1129160673 ⟨3,4,false,p1436,b1436⟩ (.node 1125076572 ⟨3,4,false,p1435,b1435⟩ .empty .empty) .empty) (.node 1137328875 ⟨3,4,false,p1438,b1438⟩ .empty .empty)) (.node 1153665279 ⟨3,4,false,p1585,b1585⟩ (.node 1149581178 ⟨3,4,false,p1584,b1584⟩ .empty .empty) (.node 1157749380 ⟨3,4,false,p1586,b1586⟩ .empty .empty))) (.node 1186338087 ⟨3,4,false,p1943,b1943⟩ (.node 1174085784 ⟨3,4,false,p1717,b1717⟩ (.node 1170001683 ⟨3,4,false,p1716,b1716⟩ .empty .empty) (.node 1178169885 ⟨3,4,false,p1798,b1798⟩ .empty .empty)) (.node 1194506289 ⟨3,4,false,p1945,b1945⟩ (.node 1190422188 ⟨3,4,false,p1944,b1944⟩ .empty .empty) (.node 1198590390 ⟨3,4,false,p1946,b1946⟩ .empty .empty))))
theorem b1434 : SubtreeBound4 4 4 false p1434 :=
  checkPartition4_sound d1434 _ _ _ _ (by decide +kernel)
noncomputable def p2123 : PartialMachine 4 := unpackPartial4 1202674491
noncomputable def d2123 : SubtreeDB4 := (.node 22815736983 ⟨3,4,false,p2244,b2244⟩ (.node 13810294278 ⟨3,4,false,p2240,b2240⟩ (.node 8407028655 ⟨3,4,false,p2126,b2126⟩ (.node 6605940114 ⟨3,4,false,p2125,b2125⟩ (.node 4804851573 ⟨3,4,false,p2124,b2124⟩ .empty .empty) .empty) (.node 10208117196 ⟨3,4,false,p2127,b2127⟩ .empty .empty)) (.node 17412471360 ⟨3,4,false,p2242,b2242⟩ (.node 15611382819 ⟨3,4,false,p2241,b2241⟩ .empty .empty) (.node 19213559901 ⟨3,4,false,p2243,b2243⟩ .empty .empty))) (.node 31821179688 ⟨3,4,false,p2552,b2552⟩ (.node 26417914065 ⟨3,4,false,p2438,b2438⟩ (.node 24616825524 ⟨3,4,false,p2389,b2389⟩ .empty .empty) (.node 28219002606 ⟨3,4,false,p2439,b2439⟩ .empty .empty)) (.node 35423356770 ⟨3,4,false,p2554,b2554⟩ (.node 33622268229 ⟨3,4,false,p2553,b2553⟩ .empty .empty) (.node 37224445311 ⟨3,4,false,p2555,b2555⟩ .empty .empty))))
theorem b2123 : SubtreeBound4 4 4 false p2123 :=
  checkPartition4_sound d2123 _ _ _ _ (by decide +kernel)
noncomputable def p2652 : PartialMachine 4 := unpackPartial4 1288440612
noncomputable def d2652 : SubtreeDB4 := (.node 22901503104 ⟨3,4,false,p3173,b3173⟩ (.node 13896060399 ⟨3,4,false,p2817,b2817⟩ (.node 8492794776 ⟨3,4,false,p2815,b2815⟩ (.node 6691706235 ⟨3,4,false,p2814,b2814⟩ (.node 4890617694 ⟨3,4,false,p2653,b2653⟩ .empty .empty) .empty) (.node 10293883317 ⟨3,4,false,p2816,b2816⟩ .empty .empty)) (.node 17498237481 ⟨3,4,false,p3075,b3075⟩ (.node 15697148940 ⟨3,4,false,p2946,b2946⟩ .empty .empty) (.node 19299326022 ⟨3,4,false,p3172,b3172⟩ .empty .empty))) (.node 31906945809 ⟨3,4,false,p3529,b3529⟩ (.node 26503680186 ⟨3,4,false,p3527,b3527⟩ (.node 24702591645 ⟨3,4,false,p3382,b3382⟩ .empty .empty) (.node 28304768727 ⟨3,4,false,p3528,b3528⟩ .empty .empty)) (.node 35509122891 ⟨3,4,false,p3883,b3883⟩ (.node 33708034350 ⟨3,4,false,p3706,b3706⟩ .empty .empty) (.node 37310211432 ⟨3,4,false,p4028,b4028⟩ .empty .empty))))
theorem b2652 : SubtreeBound4 4 4 false p2652 :=
  checkPartition4_sound d2652 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part134
