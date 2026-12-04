import SchneewolfMath.BusyBeaver.BB4.Part169Join000
import SchneewolfMath.BusyBeaver.BB4.Part169Join001
import SchneewolfMath.BusyBeaver.BB4.Part169Join002
import SchneewolfMath.BusyBeaver.BB4.Part169Tree000
import SchneewolfMath.BusyBeaver.BB4.Part169Tree002
import SchneewolfMath.BusyBeaver.BB4.Part169Tree004
import SchneewolfMath.BusyBeaver.BB4.Part169Tree005
import SchneewolfMath.BusyBeaver.BB4.Part169Tree006
import SchneewolfMath.BusyBeaver.BB4.Part169Tree007
import SchneewolfMath.BusyBeaver.BB4.Part169Tree008
import SchneewolfMath.BusyBeaver.BB4.Part169Tree009
import SchneewolfMath.BusyBeaver.BB4.Part169Tree010
import SchneewolfMath.BusyBeaver.BB4.Part169Tree012
import SchneewolfMath.BusyBeaver.BB4.Part169Tree013
import SchneewolfMath.BusyBeaver.BB4.Part169Tree014
import SchneewolfMath.BusyBeaver.BB4.Part169Tree016
import SchneewolfMath.BusyBeaver.BB4.Part169Tree017
import SchneewolfMath.BusyBeaver.BB4.Part169Tree018
import SchneewolfMath.BusyBeaver.BB4.Part169Tree019
import SchneewolfMath.BusyBeaver.BB4.Part169Tree020
import SchneewolfMath.BusyBeaver.BB4.Part169Tree021
import SchneewolfMath.BusyBeaver.BB4.Part169Tree023
import SchneewolfMath.BusyBeaver.BB4.Part169Tree024
import SchneewolfMath.BusyBeaver.BB4.Part169Tree025
import SchneewolfMath.BusyBeaver.BB4.Part169Tree027
import SchneewolfMath.BusyBeaver.BB4.Part169Tree029
import SchneewolfMath.BusyBeaver.BB4.Part169Tree030
import SchneewolfMath.BusyBeaver.BB4.Part169Tree032
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def p4 : PartialMachine 4 := unpackPartial4 17315001
noncomputable def d4 : SubtreeDB4 := (.node 1046508453 ⟨3,4,false,p45,b45⟩ (.node 617677848 ⟨3,4,false,p9,b9⟩ (.node 360379485 ⟨3,4,false,p7,b7⟩ (.node 274613364 ⟨3,4,false,p6,b6⟩ (.node 188847243 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 446145606 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 789210090 ⟨3,4,false,p11,b11⟩ (.node 703443969 ⟨3,4,false,p10,b10⟩ .empty .empty) (.node 874976211 ⟨3,4,false,p12,b12⟩ .empty .empty))) (.node 1475339058 ⟨3,4,false,p225,b225⟩ (.node 1218040695 ⟨3,4,false,p223,b223⟩ (.node 1132274574 ⟨3,4,false,p222,b222⟩ .empty .empty) (.node 1303806816 ⟨3,4,false,p224,b224⟩ .empty .empty)) (.node 1646871300 ⟨3,4,false,p227,b227⟩ (.node 1561105179 ⟨3,4,false,p226,b226⟩ .empty .empty) (.node 1732637421 ⟨3,4,false,p260,b260⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p373 : PartialMachine 4 := unpackPartial4 17703963
noncomputable def d373 : SubtreeDB4 := (.node 17815095 ⟨3,3,false,p894,b894⟩ (.node 17768790 ⟨3,3,false,p682,b682⟩ (.node 17741007 ⟨3,3,false,p536,b536⟩ (.node 17731746 ⟨3,3,false,p455,b455⟩ (.node 17722485 ⟨3,3,false,p374,b374⟩ .empty .empty) .empty) (.node 17750268 ⟨3,4,false,p537,b537⟩ .empty .empty)) (.node 17787312 ⟨3,3,false,p764,b764⟩ (.node 17778051 ⟨3,3,false,p683,b683⟩ .empty .empty) (.node 17796573 ⟨3,4,false,p765,b765⟩ .empty .empty))) (.node 17861400 ⟨3,3,false,p1234,b1234⟩ (.node 17833617 ⟨3,3,false,p1056,b1056⟩ (.node 17824356 ⟨3,3,false,p975,b975⟩ .empty .empty) (.node 17842878 ⟨3,4,false,p1057,b1057⟩ .empty .empty)) (.node 17879922 ⟨3,3,false,p1236,b1236⟩ (.node 17870661 ⟨3,3,false,p1235,b1235⟩ .empty .empty) (.node 17889183 ⟨3,4,false,p1237,b1237⟩ .empty .empty))))
theorem b373 : SubtreeBound4 4 3 false p373 :=
  checkPartition4_sound d373 _ _ _ _ (by decide +kernel)
noncomputable def p1366 : PartialMachine 4 := unpackPartial4 17898444
noncomputable def d1366 : SubtreeDB4 := (.node 18009576 ⟨3,3,false,p1759,b1759⟩ (.node 17963271 ⟨3,3,false,p1467,b1467⟩ (.node 17935488 ⟨3,3,false,p1369,b1369⟩ (.node 17926227 ⟨3,3,false,p1368,b1368⟩ (.node 17916966 ⟨3,3,false,p1367,b1367⟩ .empty .empty) .empty) (.node 17944749 ⟨3,4,false,p1370,b1370⟩ .empty .empty)) (.node 17981793 ⟨3,3,false,p1549,b1549⟩ (.node 17972532 ⟨3,3,false,p1548,b1548⟩ .empty .empty) (.node 17991054 ⟨3,4,false,p1550,b1550⟩ .empty .empty))) (.node 18055881 ⟨3,3,false,p1955,b1955⟩ (.node 18028098 ⟨3,3,false,p1841,b1841⟩ (.node 18018837 ⟨3,3,false,p1840,b1840⟩ .empty .empty) (.node 18037359 ⟨3,4,false,p1842,b1842⟩ .empty .empty)) (.node 18074403 ⟨3,3,false,p2037,b2037⟩ (.node 18065142 ⟨3,3,false,p2036,b2036⟩ .empty .empty) (.node 18083664 ⟨3,4,false,p2038,b2038⟩ .empty .empty))))
theorem b1366 : SubtreeBound4 4 3 false p1366 :=
  checkPartition4_sound d1366 _ _ _ _ (by decide +kernel)
noncomputable def p2264 : PartialMachine 4 := unpackPartial4 18287406
noncomputable def d2264 : SubtreeDB4 := (.node 1047480858 ⟨3,4,false,p2721,b2721⟩ (.node 618650253 ⟨3,4,false,p2365,b2365⟩ (.node 361351890 ⟨3,4,false,p2363,b2363⟩ (.node 275585769 ⟨3,4,false,p2266,b2266⟩ (.node 189819648 ⟨3,4,false,p2265,b2265⟩ .empty .empty) .empty) (.node 447118011 ⟨3,4,false,p2364,b2364⟩ .empty .empty)) (.node 790182495 ⟨3,4,false,p2687,b2687⟩ (.node 704416374 ⟨3,4,false,p2478,b2478⟩ .empty .empty) (.node 875948616 ⟨3,4,false,p2688,b2688⟩ .empty .empty))) (.node 1476311463 ⟨3,4,false,p3125,b3125⟩ (.node 1219013100 ⟨3,4,false,p3027,b3027⟩ (.node 1133246979 ⟨3,4,false,p2914,b2914⟩ .empty .empty) (.node 1304779221 ⟨3,4,false,p3124,b3124⟩ .empty .empty)) (.node 1647843705 ⟨3,4,false,p3479,b3479⟩ (.node 1562077584 ⟨3,4,false,p3350,b3350⟩ .empty .empty) (.node 1733609826 ⟨3,4,false,p3480,b3480⟩ .empty .empty))))
theorem b2264 : SubtreeBound4 4 4 false p2264 :=
  checkPartition4_sound d2264 _ _ _ _ (by decide +kernel)
noncomputable def p3561 : PartialMachine 4 := unpackPartial4 18676368
noncomputable def d3561 : SubtreeDB4 := (.node 18787500 ⟨3,3,false,p4194,b4194⟩ (.node 18741195 ⟨3,3,false,p3742,b3742⟩ (.node 18713412 ⟨3,3,false,p3644,b3644⟩ (.node 18704151 ⟨3,3,false,p3643,b3643⟩ (.node 18694890 ⟨3,3,false,p3562,b3562⟩ .empty .empty) .empty) (.node 18722673 ⟨3,4,false,p3645,b3645⟩ .empty .empty)) (.node 18759717 ⟨3,3,false,p3904,b3904⟩ (.node 18750456 ⟨3,3,false,p3823,b3823⟩ .empty .empty) (.node 18768978 ⟨3,4,false,p3985,b3985⟩ .empty .empty))) (.node 18833805 ⟨3,3,false,p4406,b4406⟩ (.node 18806022 ⟨3,3,false,p4276,b4276⟩ (.node 18796761 ⟨3,3,false,p4275,b4275⟩ .empty .empty) (.node 18815283 ⟨3,4,false,p4277,b4277⟩ .empty .empty)) (.node 18852327 ⟨3,3,false,p4408,b4408⟩ (.node 18843066 ⟨3,3,false,p4407,b4407⟩ .empty .empty) (.node 18861588 ⟨3,4,false,p4489,b4489⟩ .empty .empty))))
theorem b3561 : SubtreeBound4 4 3 false p3561 :=
  checkPartition4_sound d3561 _ _ _ _ (by decide +kernel)
noncomputable def p4700 : PartialMachine 4 := unpackPartial4 19259811
noncomputable def d4700 : SubtreeDB4 := (.node 1048453263 ⟨3,4,false,p4997,b4997⟩ (.node 619622658 ⟨3,4,false,p4705,b4705⟩ (.node 362324295 ⟨3,4,false,p4703,b4703⟩ (.node 276558174 ⟨3,4,false,p4702,b4702⟩ (.node 190792053 ⟨3,4,false,p4701,b4701⟩ .empty .empty) .empty) (.node 448090416 ⟨3,4,false,p4704,b4704⟩ .empty .empty)) (.node 791154900 ⟨3,4,false,p4915,b4915⟩ (.node 705388779 ⟨3,4,false,p4818,b4818⟩ .empty .empty) (.node 876921021 ⟨3,4,false,p4916,b4916⟩ .empty .empty))) (.node 1477283868 ⟨3,4,false,p5177,b5177⟩ (.node 1219985505 ⟨3,4,false,p5175,b5175⟩ (.node 1134219384 ⟨3,4,false,p5174,b5174⟩ .empty .empty) (.node 1305751626 ⟨3,4,false,p5176,b5176⟩ .empty .empty)) (.node 1648816110 ⟨3,4,false,p5531,b5531⟩ (.node 1563049989 ⟨3,4,false,p5370,b5370⟩ .empty .empty) (.node 1734582231 ⟨3,4,false,p5532,b5532⟩ .empty .empty))))
theorem b4700 : SubtreeBound4 4 4 false p4700 :=
  checkPartition4_sound d4700 _ _ _ _ (by decide +kernel)
noncomputable def p5661 : PartialMachine 4 := unpackPartial4 19648773
noncomputable def d5661 : SubtreeDB4 := (.node 19759905 ⟨3,3,false,p6150,b6150⟩ (.node 19713600 ⟨3,3,false,p5986,b5986⟩ (.node 19685817 ⟨3,3,false,p5824,b5824⟩ (.node 19676556 ⟨3,3,false,p5743,b5743⟩ (.node 19667295 ⟨3,3,false,p5662,b5662⟩ .empty .empty) .empty) (.node 19695078 ⟨3,4,false,p5825,b5825⟩ .empty .empty)) (.node 19732122 ⟨3,3,false,p6068,b6068⟩ (.node 19722861 ⟨3,3,false,p5987,b5987⟩ .empty .empty) (.node 19741383 ⟨3,4,false,p6069,b6069⟩ .empty .empty))) (.node 19806210 ⟨3,3,false,p6506,b6506⟩ (.node 19778427 ⟨3,3,false,p6312,b6312⟩ (.node 19769166 ⟨3,3,false,p6231,b6231⟩ .empty .empty) (.node 19787688 ⟨3,4,false,p6313,b6313⟩ .empty .empty)) (.node 19824732 ⟨3,3,false,p6508,b6508⟩ (.node 19815471 ⟨3,3,false,p6507,b6507⟩ .empty .empty) (.node 19833993 ⟨3,4,false,p6509,b6509⟩ .empty .empty))))
theorem b5661 : SubtreeBound4 4 3 false p5661 :=
  checkPartition4_sound d5661 _ _ _ _ (by decide +kernel)
noncomputable def p6624 : PartialMachine 4 := unpackPartial4 20232216
noncomputable def d6624 : SubtreeDB4 := (.node 1049425668 ⟨3,4,false,p7401,b7401⟩ (.node 620595063 ⟨3,4,false,p7077,b7077⟩ (.node 363296700 ⟨3,4,false,p6963,b6963⟩ (.node 277530579 ⟨3,4,false,p6786,b6786⟩ (.node 191764458 ⟨3,4,false,p6625,b6625⟩ .empty .empty) .empty) (.node 449062821 ⟨3,4,false,p6964,b6964⟩ .empty .empty)) (.node 792127305 ⟨3,4,false,p7367,b7367⟩ (.node 706361184 ⟨3,4,false,p7174,b7174⟩ .empty .empty) (.node 877893426 ⟨3,4,false,p7368,b7368⟩ .empty .empty))) (.node 1478256273 ⟨3,4,false,p7901,b7901⟩ (.node 1220957910 ⟨3,4,false,p7771,b7771⟩ (.node 1135191789 ⟨3,4,false,p7578,b7578⟩ .empty .empty) (.node 1306724031 ⟨3,4,false,p7772,b7772⟩ .empty .empty)) (.node 1649788515 ⟨3,4,false,p8175,b8175⟩ (.node 1564022394 ⟨3,4,false,p8046,b8046⟩ .empty .empty) (.node 1735554636 ⟨3,4,false,p8176,b8176⟩ .empty .empty))))
theorem b6624 : SubtreeBound4 4 4 false p6624 :=
  checkPartition4_sound d6624 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part169
