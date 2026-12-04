import SchneewolfMath.BusyBeaver.BB4.Part099Join000
import SchneewolfMath.BusyBeaver.BB4.Part099Join001
import SchneewolfMath.BusyBeaver.BB4.Part099Tree000
import SchneewolfMath.BusyBeaver.BB4.Part099Tree001
import SchneewolfMath.BusyBeaver.BB4.Part099Tree002
import SchneewolfMath.BusyBeaver.BB4.Part099Tree003
import SchneewolfMath.BusyBeaver.BB4.Part099Tree005
import SchneewolfMath.BusyBeaver.BB4.Part099Tree006
import SchneewolfMath.BusyBeaver.BB4.Part099Tree007
import SchneewolfMath.BusyBeaver.BB4.Part099Tree008
import SchneewolfMath.BusyBeaver.BB4.Part099Tree010
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part099
noncomputable def p4 : PartialMachine 4 := unpackPartial4 1010790
noncomputable def d4 : SubtreeDB4 := (.node 1030204242 ⟨3,4,false,p13,b13⟩ (.node 601373637 ⟨3,4,false,p9,b9⟩ (.node 344075274 ⟨3,4,false,p7,b7⟩ (.node 258309153 ⟨3,4,false,p6,b6⟩ (.node 172543032 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 429841395 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 772905879 ⟨3,4,false,p11,b11⟩ (.node 687139758 ⟨3,4,false,p10,b10⟩ .empty .empty) (.node 858672000 ⟨3,4,false,p12,b12⟩ .empty .empty))) (.node 1459034847 ⟨3,4,false,p65,b65⟩ (.node 1201736484 ⟨3,4,false,p63,b63⟩ (.node 1115970363 ⟨3,4,false,p62,b62⟩ .empty .empty) (.node 1287502605 ⟨3,4,false,p64,b64⟩ .empty .empty)) (.node 1630567089 ⟨3,4,false,p115,b115⟩ (.node 1544800968 ⟨3,4,false,p114,b114⟩ .empty .empty) (.node 1716333210 ⟨3,4,false,p180,b180⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p184 : PartialMachine 4 := unpackPartial4 1983195
noncomputable def d184 : SubtreeDB4 := (.node 1031176647 ⟨3,4,false,p193,b193⟩ (.node 602346042 ⟨3,4,false,p189,b189⟩ (.node 345047679 ⟨3,4,false,p187,b187⟩ (.node 259281558 ⟨3,4,false,p186,b186⟩ (.node 173515437 ⟨3,4,false,p185,b185⟩ .empty .empty) .empty) (.node 430813800 ⟨3,4,false,p188,b188⟩ .empty .empty)) (.node 773878284 ⟨3,4,false,p191,b191⟩ (.node 688112163 ⟨3,4,false,p190,b190⟩ .empty .empty) (.node 859644405 ⟨3,4,false,p192,b192⟩ .empty .empty))) (.node 1460007252 ⟨3,4,false,p309,b309⟩ (.node 1202708889 ⟨3,4,false,p243,b243⟩ (.node 1116942768 ⟨3,4,false,p242,b242⟩ .empty .empty) (.node 1288475010 ⟨3,4,false,p308,b308⟩ .empty .empty)) (.node 1631539494 ⟨3,4,false,p359,b359⟩ (.node 1545773373 ⟨3,4,false,p358,b358⟩ .empty .empty) (.node 1717305615 ⟨3,4,false,p360,b360⟩ .empty .empty))))
theorem b184 : SubtreeBound4 4 4 false p184 :=
  checkPartition4_sound d184 _ _ _ _ (by decide +kernel)
noncomputable def p361 : PartialMachine 4 := unpackPartial4 2372157
noncomputable def d361 : SubtreeDB4 := (.node 51381369 ⟨3,3,false,p434,b434⟩ (.node 30960864 ⟨3,3,false,p398,b398⟩ (.node 18708561 ⟨3,3,false,p364,b364⟩ (.node 14624460 ⟨3,3,false,p363,b363⟩ (.node 10540359 ⟨3,3,false,p362,b362⟩ .empty .empty) .empty) (.node 22792662 ⟨3,4,false,p365,b365⟩ .empty .empty)) (.node 39129066 ⟨3,3,false,p400,b400⟩ (.node 35044965 ⟨3,3,false,p399,b399⟩ .empty .empty) (.node 43213167 ⟨3,4,false,p401,b401⟩ .empty .empty))) (.node 71801874 ⟨3,3,false,p534,b534⟩ (.node 59549571 ⟨3,3,false,p436,b436⟩ (.node 55465470 ⟨3,3,false,p435,b435⟩ .empty .empty) (.node 63633672 ⟨3,4,false,p437,b437⟩ .empty .empty)) (.node 79970076 ⟨3,3,false,p536,b536⟩ (.node 75885975 ⟨3,3,false,p535,b535⟩ .empty .empty) (.node 84054177 ⟨3,4,false,p617,b617⟩ .empty .empty))))
theorem b361 : SubtreeBound4 4 3 false p361 :=
  checkPartition4_sound d361 _ _ _ _ (by decide +kernel)
noncomputable def p748 : PartialMachine 4 := unpackPartial4 2955600
noncomputable def d748 : SubtreeDB4 := (.node 1032149052 ⟨3,4,false,p933,b933⟩ (.node 603318447 ⟨3,4,false,p753,b753⟩ (.node 346020084 ⟨3,4,false,p751,b751⟩ (.node 260253963 ⟨3,4,false,p750,b750⟩ (.node 174487842 ⟨3,4,false,p749,b749⟩ .empty .empty) .empty) (.node 431786205 ⟨3,4,false,p752,b752⟩ .empty .empty)) (.node 774850689 ⟨3,4,false,p835,b835⟩ (.node 689084568 ⟨3,4,false,p834,b834⟩ .empty .empty) (.node 860616810 ⟨3,4,false,p868,b868⟩ .empty .empty))) (.node 1460979657 ⟨3,4,false,p985,b985⟩ (.node 1203681294 ⟨3,4,false,p983,b983⟩ (.node 1117915173 ⟨3,4,false,p982,b982⟩ .empty .empty) (.node 1289447415 ⟨3,4,false,p984,b984⟩ .empty .empty)) (.node 1632511899 ⟨3,4,false,p1211,b1211⟩ (.node 1546745778 ⟨3,4,false,p1178,b1178⟩ .empty .empty) (.node 1718278020 ⟨3,4,false,p1356,b1356⟩ .empty .empty))))
theorem b748 : SubtreeBound4 4 4 false p748 :=
  checkPartition4_sound d748 _ _ _ _ (by decide +kernel)
noncomputable def p1501 : PartialMachine 4 := unpackPartial4 3344562
noncomputable def d1501 : SubtreeDB4 := (.node 52353774 ⟨3,3,false,p1590,b1590⟩ (.node 31933269 ⟨3,3,false,p1554,b1554⟩ (.node 19680966 ⟨3,3,false,p1504,b1504⟩ (.node 15596865 ⟨3,3,false,p1503,b1503⟩ (.node 11512764 ⟨3,3,false,p1502,b1502⟩ .empty .empty) .empty) (.node 23765067 ⟨3,4,false,p1505,b1505⟩ .empty .empty)) (.node 40101471 ⟨3,3,false,p1556,b1556⟩ (.node 36017370 ⟨3,3,false,p1555,b1555⟩ .empty .empty) (.node 44185572 ⟨3,4,false,p1557,b1557⟩ .empty .empty))) (.node 72774279 ⟨3,3,false,p1802,b1802⟩ (.node 60521976 ⟨3,3,false,p1592,b1592⟩ (.node 56437875 ⟨3,3,false,p1591,b1591⟩ .empty .empty) (.node 64606077 ⟨3,4,false,p1673,b1673⟩ .empty .empty)) (.node 80942481 ⟨3,3,false,p1804,b1804⟩ (.node 76858380 ⟨3,3,false,p1803,b1803⟩ .empty .empty) (.node 85026582 ⟨3,4,false,p1805,b1805⟩ .empty .empty))))
theorem b1501 : SubtreeBound4 4 3 false p1501 :=
  checkPartition4_sound d1501 _ _ _ _ (by decide +kernel)
noncomputable def p1904 : PartialMachine 4 := unpackPartial4 3928005
noncomputable def d1904 : SubtreeDB4 := (.node 1033121457 ⟨3,4,false,p2073,b2073⟩ (.node 604290852 ⟨3,4,false,p2069,b2069⟩ (.node 346992489 ⟨3,4,false,p1971,b1971⟩ (.node 261226368 ⟨3,4,false,p1970,b1970⟩ (.node 175460247 ⟨3,4,false,p1905,b1905⟩ .empty .empty) .empty) (.node 432758610 ⟨3,4,false,p2004,b2004⟩ .empty .empty)) (.node 775823094 ⟨3,4,false,p2071,b2071⟩ (.node 690056973 ⟨3,4,false,p2070,b2070⟩ .empty .empty) (.node 861589215 ⟨3,4,false,p2072,b2072⟩ .empty .empty))) (.node 1461952062 ⟨3,4,false,p2509,b2509⟩ (.node 1204653699 ⟨3,4,false,p2251,b2251⟩ (.node 1118887578 ⟨3,4,false,p2250,b2250⟩ .empty .empty) (.node 1290419820 ⟨3,4,false,p2380,b2380⟩ .empty .empty)) (.node 1633484304 ⟨3,4,false,p2655,b2655⟩ (.node 1547718183 ⟨3,4,false,p2622,b2622⟩ .empty .empty) (.node 1719250425 ⟨3,4,false,p2656,b2656⟩ .empty .empty))))
theorem b1904 : SubtreeBound4 4 4 false p1904 :=
  checkPartition4_sound d1904 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part099
