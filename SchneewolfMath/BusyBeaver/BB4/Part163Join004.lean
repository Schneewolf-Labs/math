import SchneewolfMath.BusyBeaver.BB4.Part163Join000
import SchneewolfMath.BusyBeaver.BB4.Part163Join001
import SchneewolfMath.BusyBeaver.BB4.Part163Join002
import SchneewolfMath.BusyBeaver.BB4.Part163Join003
import SchneewolfMath.BusyBeaver.BB4.Part163Tree000
import SchneewolfMath.BusyBeaver.BB4.Part163Tree001
import SchneewolfMath.BusyBeaver.BB4.Part163Tree003
import SchneewolfMath.BusyBeaver.BB4.Part163Tree005
import SchneewolfMath.BusyBeaver.BB4.Part163Tree007
import SchneewolfMath.BusyBeaver.BB4.Part163Tree008
import SchneewolfMath.BusyBeaver.BB4.Part163Tree009
import SchneewolfMath.BusyBeaver.BB4.Part163Tree011
import SchneewolfMath.BusyBeaver.BB4.Part163Tree012
import SchneewolfMath.BusyBeaver.BB4.Part163Tree015
import SchneewolfMath.BusyBeaver.BB4.Part163Tree016
import SchneewolfMath.BusyBeaver.BB4.Part163Tree017
import SchneewolfMath.BusyBeaver.BB4.Part163Tree018
import SchneewolfMath.BusyBeaver.BB4.Part163Tree019
import SchneewolfMath.BusyBeaver.BB4.Part163Tree020
import SchneewolfMath.BusyBeaver.BB4.Part163Tree023
import SchneewolfMath.BusyBeaver.BB4.Part163Tree024
import SchneewolfMath.BusyBeaver.BB4.Part163Tree026
import SchneewolfMath.BusyBeaver.BB4.Part163Tree029
import SchneewolfMath.BusyBeaver.BB4.Part163Tree030
import SchneewolfMath.BusyBeaver.BB4.Part163Tree031
import SchneewolfMath.BusyBeaver.BB4.Part163Tree032
import SchneewolfMath.BusyBeaver.BB4.Part163Tree033
import SchneewolfMath.BusyBeaver.BB4.Part163Tree034
import SchneewolfMath.BusyBeaver.BB4.Part163Tree036
import SchneewolfMath.BusyBeaver.BB4.Part163Tree039
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part163
noncomputable def p4 : PartialMachine 4 := unpackPartial4 1107810
noncomputable def d4 : SubtreeDB4 := (.node 1030301262 ⟨3,4,false,p237,b237⟩ (.node 601470657 ⟨3,4,false,p9,b9⟩ (.node 344172294 ⟨3,4,false,p7,b7⟩ (.node 258406173 ⟨3,4,false,p6,b6⟩ (.node 172640052 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 429938415 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 773002899 ⟨3,4,false,p123,b123⟩ (.node 687236778 ⟨3,4,false,p122,b122⟩ .empty .empty) (.node 858769020 ⟨3,4,false,p124,b124⟩ .empty .empty))) (.node 1459131867 ⟨3,4,false,p337,b337⟩ (.node 1201833504 ⟨3,4,false,p335,b335⟩ (.node 1116067383 ⟨3,4,false,p334,b334⟩ .empty .empty) (.node 1287599625 ⟨3,4,false,p336,b336⟩ .empty .empty)) (.node 1630664109 ⟨3,4,false,p515,b515⟩ (.node 1544897988 ⟨3,4,false,p514,b514⟩ .empty .empty) (.node 1716430230 ⟨3,4,false,p628,b628⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p821 : PartialMachine 4 := unpackPartial4 1496772
noncomputable def d821 : SubtreeDB4 := (.node 1497024 ⟨3,3,false,p1214,b1214⟩ (.node 1496919 ⟨3,3,false,p1002,b1002⟩ (.node 1496856 ⟨3,3,false,p824,b824⟩ (.node 1496835 ⟨3,3,false,p823,b823⟩ (.node 1496814 ⟨3,3,false,p822,b822⟩ .empty .empty) .empty) (.node 1496877 ⟨3,4,false,p905,b905⟩ .empty .empty)) (.node 1496961 ⟨3,3,false,p1004,b1004⟩ (.node 1496940 ⟨3,3,false,p1003,b1003⟩ .empty .empty) (.node 1496982 ⟨3,4,false,p1085,b1085⟩ .empty .empty))) (.node 1497129 ⟨3,3,false,p1442,b1442⟩ (.node 1497066 ⟨3,3,false,p1296,b1296⟩ (.node 1497045 ⟨3,3,false,p1295,b1295⟩ .empty .empty) (.node 1497087 ⟨3,4,false,p1297,b1297⟩ .empty .empty)) (.node 1497171 ⟨3,3,false,p1604,b1604⟩ (.node 1497150 ⟨3,3,false,p1523,b1523⟩ .empty .empty) (.node 1497192 ⟨3,4,false,p1685,b1685⟩ .empty .empty))))
theorem b821 : SubtreeBound4 4 3 false p821 :=
  checkPartition4_sound d821 _ _ _ _ (by decide +kernel)
noncomputable def p1879 : PartialMachine 4 := unpackPartial4 1885734
noncomputable def d1879 : SubtreeDB4 := (.node 50894946 ⟨3,3,false,p2144,b2144⟩ (.node 30474441 ⟨3,3,false,p1948,b1948⟩ (.node 18222138 ⟨3,3,false,p1882,b1882⟩ (.node 14138037 ⟨3,3,false,p1881,b1881⟩ (.node 10053936 ⟨3,3,false,p1880,b1880⟩ .empty .empty) .empty) (.node 22306239 ⟨3,4,false,p1883,b1883⟩ .empty .empty)) (.node 38642643 ⟨3,3,false,p2030,b2030⟩ (.node 34558542 ⟨3,3,false,p2029,b2029⟩ .empty .empty) (.node 42726744 ⟨3,4,false,p2031,b2031⟩ .empty .empty))) (.node 71315451 ⟨3,3,false,p2244,b2244⟩ (.node 59063148 ⟨3,3,false,p2146,b2146⟩ (.node 54979047 ⟨3,3,false,p2145,b2145⟩ .empty .empty) (.node 63147249 ⟨3,4,false,p2147,b2147⟩ .empty .empty)) (.node 79483653 ⟨3,3,false,p2326,b2326⟩ (.node 75399552 ⟨3,3,false,p2325,b2325⟩ .empty .empty) (.node 83567754 ⟨3,4,false,p2327,b2327⟩ .empty .empty))))
theorem b1879 : SubtreeBound4 4 3 false p1879 :=
  checkPartition4_sound d1879 _ _ _ _ (by decide +kernel)
noncomputable def p2504 : PartialMachine 4 := unpackPartial4 2080215
noncomputable def d2504 : SubtreeDB4 := (.node 21615142707 ⟨3,4,false,p3073,b3073⟩ (.node 12609700002 ⟨3,4,false,p2701,b2701⟩ (.node 7206434379 ⟨3,4,false,p2507,b2507⟩ (.node 5405345838 ⟨3,4,false,p2506,b2506⟩ (.node 3604257297 ⟨3,4,false,p2505,b2505⟩ .empty .empty) .empty) (.node 9007522920 ⟨3,4,false,p2636,b2636⟩ .empty .empty)) (.node 16211877084 ⟨3,4,false,p2863,b2863⟩ (.node 14410788543 ⟨3,4,false,p2862,b2862⟩ .empty .empty) (.node 18012965625 ⟨3,4,false,p3024,b3024⟩ .empty .empty))) (.node 30620585412 ⟨3,4,false,p3333,b3333⟩ (.node 25217319789 ⟨3,4,false,p3219,b3219⟩ (.node 23416231248 ⟨3,4,false,p3218,b3218⟩ .empty .empty) (.node 27018408330 ⟨3,4,false,p3220,b3220⟩ .empty .empty)) (.node 34222762494 ⟨3,4,false,p3671,b3671⟩ (.node 32421673953 ⟨3,4,false,p3542,b3542⟩ .empty .empty) (.node 36023851035 ⟨3,4,false,p3864,b3864⟩ .empty .empty))))
theorem b2504 : SubtreeBound4 4 4 false p2504 :=
  checkPartition4_sound d2504 _ _ _ _ (by decide +kernel)
noncomputable def p4025 : PartialMachine 4 := unpackPartial4 2469177
noncomputable def d4025 : SubtreeDB4 := (.node 51478389 ⟨3,3,false,p4322,b4322⟩ (.node 31057884 ⟨3,3,false,p4110,b4110⟩ (.node 18805581 ⟨3,3,false,p4028,b4028⟩ (.node 14721480 ⟨3,3,false,p4027,b4027⟩ (.node 10637379 ⟨3,3,false,p4026,b4026⟩ .empty .empty) .empty) (.node 22889682 ⟨3,4,false,p4029,b4029⟩ .empty .empty)) (.node 39226086 ⟨3,3,false,p4192,b4192⟩ (.node 35141985 ⟨3,3,false,p4191,b4191⟩ .empty .empty) (.node 43310187 ⟨3,4,false,p4193,b4193⟩ .empty .empty))) (.node 71898894 ⟨3,3,false,p4422,b4422⟩ (.node 59646591 ⟨3,3,false,p4324,b4324⟩ (.node 55562490 ⟨3,3,false,p4323,b4323⟩ .empty .empty) (.node 63730692 ⟨3,4,false,p4325,b4325⟩ .empty .empty)) (.node 80067096 ⟨3,3,false,p4504,b4504⟩ (.node 75982995 ⟨3,3,false,p4503,b4503⟩ .empty .empty) (.node 84151197 ⟨3,4,false,p4585,b4585⟩ .empty .empty))))
theorem b4025 : SubtreeBound4 4 3 false p4025 :=
  checkPartition4_sound d4025 _ _ _ _ (by decide +kernel)
noncomputable def p4780 : PartialMachine 4 := unpackPartial4 3052620
noncomputable def d4780 : SubtreeDB4 := (.node 1032246072 ⟨3,4,false,p5141,b5141⟩ (.node 603415467 ⟨3,4,false,p4785,b4785⟩ (.node 346117104 ⟨3,4,false,p4783,b4783⟩ (.node 260350983 ⟨3,4,false,p4782,b4782⟩ (.node 174584862 ⟨3,4,false,p4781,b4781⟩ .empty .empty) .empty) (.node 431883225 ⟨3,4,false,p4784,b4784⟩ .empty .empty)) (.node 774947709 ⟨3,4,false,p4931,b4931⟩ (.node 689181588 ⟨3,4,false,p4930,b4930⟩ .empty .empty) (.node 860713830 ⟨3,4,false,p5028,b5028⟩ .empty .empty))) (.node 1461076677 ⟨3,4,false,p5241,b5241⟩ (.node 1203778314 ⟨3,4,false,p5239,b5239⟩ (.node 1118012193 ⟨3,4,false,p5238,b5238⟩ .empty .empty) (.node 1289544435 ⟨3,4,false,p5240,b5240⟩ .empty .empty)) (.node 1632608919 ⟨3,4,false,p5547,b5547⟩ (.node 1546842798 ⟨3,4,false,p5450,b5450⟩ .empty .empty) (.node 1718375040 ⟨3,4,false,p5724,b5724⟩ .empty .empty))))
theorem b4780 : SubtreeBound4 4 4 false p4780 :=
  checkPartition4_sound d4780 _ _ _ _ (by decide +kernel)
noncomputable def p5885 : PartialMachine 4 := unpackPartial4 3441582
noncomputable def d5885 : SubtreeDB4 := (.node 3441834 ⟨3,3,false,p6502,b6502⟩ (.node 3441729 ⟨3,3,false,p6146,b6146⟩ (.node 3441666 ⟨3,3,false,p5888,b5888⟩ (.node 3441645 ⟨3,3,false,p5887,b5887⟩ (.node 3441624 ⟨3,3,false,p5886,b5886⟩ .empty .empty) .empty) (.node 3441687 ⟨3,4,false,p5969,b5969⟩ .empty .empty)) (.node 3441771 ⟨3,3,false,p6228,b6228⟩ (.node 3441750 ⟨3,3,false,p6147,b6147⟩ .empty .empty) (.node 3441792 ⟨3,4,false,p6309,b6309⟩ .empty .empty))) (.node 3441939 ⟨3,3,false,p6842,b6842⟩ (.node 3441876 ⟨3,3,false,p6584,b6584⟩ (.node 3441855 ⟨3,3,false,p6583,b6583⟩ .empty .empty) (.node 3441897 ⟨3,4,false,p6665,b6665⟩ .empty .empty)) (.node 3441981 ⟨3,3,false,p7004,b7004⟩ (.node 3441960 ⟨3,3,false,p6923,b6923⟩ .empty .empty) (.node 3442002 ⟨3,4,false,p7085,b7085⟩ .empty .empty))))
theorem b5885 : SubtreeBound4 4 3 false p5885 :=
  checkPartition4_sound d5885 _ _ _ _ (by decide +kernel)
noncomputable def p7326 : PartialMachine 4 := unpackPartial4 3636063
noncomputable def d7326 : SubtreeDB4 := (.node 52645275 ⟨3,3,false,p7639,b7639⟩ (.node 32224770 ⟨3,3,false,p7411,b7411⟩ (.node 19972467 ⟨3,3,false,p7329,b7329⟩ (.node 15888366 ⟨3,3,false,p7328,b7328⟩ (.node 11804265 ⟨3,3,false,p7327,b7327⟩ .empty .empty) .empty) (.node 24056568 ⟨3,4,false,p7330,b7330⟩ .empty .empty)) (.node 40392972 ⟨3,3,false,p7493,b7493⟩ (.node 36308871 ⟨3,3,false,p7492,b7492⟩ .empty .empty) (.node 44477073 ⟨3,4,false,p7494,b7494⟩ .empty .empty))) (.node 73065780 ⟨3,3,false,p7739,b7739⟩ (.node 60813477 ⟨3,3,false,p7641,b7641⟩ (.node 56729376 ⟨3,3,false,p7640,b7640⟩ .empty .empty) (.node 64897578 ⟨3,4,false,p7642,b7642⟩ .empty .empty)) (.node 81233982 ⟨3,3,false,p7821,b7821⟩ (.node 77149881 ⟨3,3,false,p7820,b7820⟩ .empty .empty) (.node 85318083 ⟨3,4,false,p7822,b7822⟩ .empty .empty))))
theorem b7326 : SubtreeBound4 4 3 false p7326 :=
  checkPartition4_sound d7326 _ _ _ _ (by decide +kernel)
noncomputable def p8015 : PartialMachine 4 := unpackPartial4 3830544
noncomputable def d8015 : SubtreeDB4 := (.node 52839756 ⟨3,3,false,p8408,b8408⟩ (.node 32419251 ⟨3,3,false,p8212,b8212⟩ (.node 20166948 ⟨3,3,false,p8098,b8098⟩ (.node 16082847 ⟨3,3,false,p8097,b8097⟩ (.node 11998746 ⟨3,3,false,p8016,b8016⟩ .empty .empty) .empty) (.node 24251049 ⟨3,4,false,p8099,b8099⟩ .empty .empty)) (.node 40587453 ⟨3,3,false,p8294,b8294⟩ (.node 36503352 ⟨3,3,false,p8293,b8293⟩ .empty .empty) (.node 44671554 ⟨3,4,false,p8295,b8295⟩ .empty .empty))) (.node 73260261 ⟨3,3,false,p8668,b8668⟩ (.node 61007958 ⟨3,3,false,p8490,b8490⟩ (.node 56923857 ⟨3,3,false,p8489,b8489⟩ .empty .empty) (.node 65092059 ⟨3,4,false,p8491,b8491⟩ .empty .empty)) (.node 81428463 ⟨3,3,false,p8750,b8750⟩ (.node 77344362 ⟨3,3,false,p8749,b8749⟩ .empty .empty) (.node 85512564 ⟨3,4,false,p8751,b8751⟩ .empty .empty))))
theorem b8015 : SubtreeBound4 4 3 false p8015 :=
  checkPartition4_sound d8015 _ _ _ _ (by decide +kernel)
noncomputable def p8912 : PartialMachine 4 := unpackPartial4 4025025
noncomputable def d8912 : SubtreeDB4 := (.node 21617087517 ⟨3,4,false,p9913,b9913⟩ (.node 12611644812 ⟨3,4,false,p9349,b9349⟩ (.node 7208379189 ⟨3,4,false,p9091,b9091⟩ (.node 5407290648 ⟨3,4,false,p9090,b9090⟩ (.node 3606202107 ⟨3,4,false,p8913,b8913⟩ .empty .empty) .empty) (.node 9009467730 ⟨3,4,false,p9252,b9252⟩ .empty .empty)) (.node 16213821894 ⟨3,4,false,p9671,b9671⟩ (.node 14412733353 ⟨3,4,false,p9526,b9526⟩ .empty .empty) (.node 18014910435 ⟨3,4,false,p9848,b9848⟩ .empty .empty))) (.node 30622530222 ⟨3,4,false,p10333,b10333⟩ (.node 25219264599 ⟨3,4,false,p10075,b10075⟩ (.node 23418176058 ⟨3,4,false,p10074,b10074⟩ .empty .empty) (.node 27020353140 ⟨3,4,false,p10204,b10204⟩ .empty .empty)) (.node 34224707304 ⟨3,4,false,p10703,b10703⟩ (.node 32423618763 ⟨3,4,false,p10558,b10558⟩ .empty .empty) (.node 36025795845 ⟨3,4,false,p10880,b10880⟩ .empty .empty))))
theorem b8912 : SubtreeBound4 4 4 false p8912 :=
  checkPartition4_sound d8912 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part163
