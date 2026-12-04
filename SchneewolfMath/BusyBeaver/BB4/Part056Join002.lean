import SchneewolfMath.BusyBeaver.BB4.Part056Join000
import SchneewolfMath.BusyBeaver.BB4.Part056Join001
import SchneewolfMath.BusyBeaver.BB4.Part056Tree000
import SchneewolfMath.BusyBeaver.BB4.Part056Tree001
import SchneewolfMath.BusyBeaver.BB4.Part056Tree002
import SchneewolfMath.BusyBeaver.BB4.Part056Tree003
import SchneewolfMath.BusyBeaver.BB4.Part056Tree005
import SchneewolfMath.BusyBeaver.BB4.Part056Tree006
import SchneewolfMath.BusyBeaver.BB4.Part056Tree007
import SchneewolfMath.BusyBeaver.BB4.Part056Tree008
import SchneewolfMath.BusyBeaver.BB4.Part056Tree010
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part056
noncomputable def p4 : PartialMachine 4 := unpackPartial4 22177016
noncomputable def d4 : SubtreeDB4 := (.node 1051370468 ⟨3,4,false,p13,b13⟩ (.node 622539863 ⟨3,4,false,p9,b9⟩ (.node 365241500 ⟨3,4,false,p7,b7⟩ (.node 279475379 ⟨3,4,false,p6,b6⟩ (.node 193709258 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 451007621 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 794072105 ⟨3,4,false,p11,b11⟩ (.node 708305984 ⟨3,4,false,p10,b10⟩ .empty .empty) (.node 879838226 ⟨3,4,false,p12,b12⟩ .empty .empty))) (.node 1480201073 ⟨3,4,false,p65,b65⟩ (.node 1222902710 ⟨3,4,false,p63,b63⟩ (.node 1137136589 ⟨3,4,false,p62,b62⟩ .empty .empty) (.node 1308668831 ⟨3,4,false,p64,b64⟩ .empty .empty)) (.node 1651733315 ⟨3,4,false,p67,b67⟩ (.node 1565967194 ⟨3,4,false,p66,b66⟩ .empty .empty) (.node 1737499436 ⟨3,4,false,p68,b68⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p72 : PartialMachine 4 := unpackPartial4 42597521
noncomputable def d72 : SubtreeDB4 := (.node 1071790973 ⟨3,4,false,p81,b81⟩ (.node 642960368 ⟨3,4,false,p77,b77⟩ (.node 385662005 ⟨3,4,false,p75,b75⟩ (.node 299895884 ⟨3,4,false,p74,b74⟩ (.node 214129763 ⟨3,4,false,p73,b73⟩ .empty .empty) .empty) (.node 471428126 ⟨3,4,false,p76,b76⟩ .empty .empty)) (.node 814492610 ⟨3,4,false,p79,b79⟩ (.node 728726489 ⟨3,4,false,p78,b78⟩ .empty .empty) (.node 900258731 ⟨3,4,false,p80,b80⟩ .empty .empty))) (.node 1500621578 ⟨3,4,false,p197,b197⟩ (.node 1243323215 ⟨3,4,false,p195,b195⟩ (.node 1157557094 ⟨3,4,false,p146,b146⟩ .empty .empty) (.node 1329089336 ⟨3,4,false,p196,b196⟩ .empty .empty)) (.node 1672153820 ⟨3,4,false,p247,b247⟩ (.node 1586387699 ⟨3,4,false,p198,b198⟩ .empty .empty) (.node 1757919941 ⟨3,4,false,p248,b248⟩ .empty .empty))))
theorem b72 : SubtreeBound4 4 4 false p72 :=
  checkPartition4_sound d72 _ _ _ _ (by decide +kernel)
noncomputable def p249 : PartialMachine 4 := unpackPartial4 50765723
noncomputable def d249 : SubtreeDB4 := (.node 50876855 ⟨3,3,false,p322,b322⟩ (.node 50830550 ⟨3,3,false,p270,b270⟩ (.node 50802767 ⟨3,3,false,p252,b252⟩ (.node 50793506 ⟨3,3,false,p251,b251⟩ (.node 50784245 ⟨3,3,false,p250,b250⟩ .empty .empty) .empty) (.node 50812028 ⟨3,4,false,p253,b253⟩ .empty .empty)) (.node 50849072 ⟨3,3,false,p272,b272⟩ (.node 50839811 ⟨3,3,false,p271,b271⟩ .empty .empty) (.node 50858333 ⟨3,4,false,p273,b273⟩ .empty .empty))) (.node 50923160 ⟨3,3,false,p438,b438⟩ (.node 50895377 ⟨3,3,false,p324,b324⟩ (.node 50886116 ⟨3,3,false,p323,b323⟩ .empty .empty) (.node 50904638 ⟨3,4,false,p325,b325⟩ .empty .empty)) (.node 50941682 ⟨3,3,false,p520,b520⟩ (.node 50932421 ⟨3,3,false,p439,b439⟩ .empty .empty) (.node 50950943 ⟨3,4,false,p521,b521⟩ .empty .empty))))
theorem b249 : SubtreeBound4 4 3 false p249 :=
  checkPartition4_sound d249 _ _ _ _ (by decide +kernel)
noncomputable def p652 : PartialMachine 4 := unpackPartial4 63018026
noncomputable def d652 : SubtreeDB4 := (.node 1092211478 ⟨3,4,false,p789,b789⟩ (.node 663380873 ⟨3,4,false,p657,b657⟩ (.node 406082510 ⟨3,4,false,p655,b655⟩ (.node 320316389 ⟨3,4,false,p654,b654⟩ (.node 234550268 ⟨3,4,false,p653,b653⟩ .empty .empty) .empty) (.node 491848631 ⟨3,4,false,p656,b656⟩ .empty .empty)) (.node 834913115 ⟨3,4,false,p739,b739⟩ (.node 749146994 ⟨3,4,false,p706,b706⟩ .empty .empty) (.node 920679236 ⟨3,4,false,p740,b740⟩ .empty .empty))) (.node 1521042083 ⟨3,4,false,p905,b905⟩ (.node 1263743720 ⟨3,4,false,p903,b903⟩ (.node 1177977599 ⟨3,4,false,p902,b902⟩ .empty .empty) (.node 1349509841 ⟨3,4,false,p904,b904⟩ .empty .empty)) (.node 1692574325 ⟨3,4,false,p1147,b1147⟩ (.node 1606808204 ⟨3,4,false,p1018,b1018⟩ .empty .empty) (.node 1778340446 ⟨3,4,false,p1244,b1244⟩ .empty .empty))))
theorem b652 : SubtreeBound4 4 4 false p652 :=
  checkPartition4_sound d652 _ _ _ _ (by decide +kernel)
noncomputable def p1342 : PartialMachine 4 := unpackPartial4 75270329
noncomputable def d1342 : SubtreeDB4 := (.node 75381461 ⟨3,3,false,p1591,b1591⟩ (.node 75335156 ⟨3,3,false,p1523,b1523⟩ (.node 75307373 ⟨3,3,false,p1425,b1425⟩ (.node 75298112 ⟨3,3,false,p1424,b1424⟩ (.node 75288851 ⟨3,3,false,p1343,b1343⟩ .empty .empty) .empty) (.node 75316634 ⟨3,4,false,p1426,b1426⟩ .empty .empty)) (.node 75353678 ⟨3,3,false,p1525,b1525⟩ (.node 75344417 ⟨3,3,false,p1524,b1524⟩ .empty .empty) (.node 75362939 ⟨3,4,false,p1526,b1526⟩ .empty .empty))) (.node 75427766 ⟨3,3,false,p1819,b1819⟩ (.node 75399983 ⟨3,3,false,p1673,b1673⟩ (.node 75390722 ⟨3,3,false,p1672,b1672⟩ .empty .empty) (.node 75409244 ⟨3,4,false,p1674,b1674⟩ .empty .empty)) (.node 75446288 ⟨3,3,false,p1821,b1821⟩ (.node 75437027 ⟨3,3,false,p1820,b1820⟩ .empty .empty) (.node 75455549 ⟨3,4,false,p1822,b1822⟩ .empty .empty))))
theorem b1342 : SubtreeBound4 4 3 false p1342 :=
  checkPartition4_sound d1342 _ _ _ _ (by decide +kernel)
noncomputable def p1920 : PartialMachine 4 := unpackPartial4 83438531
noncomputable def d1920 : SubtreeDB4 := (.node 1112631983 ⟨3,4,false,p2105,b2105⟩ (.node 683801378 ⟨3,4,false,p2101,b2101⟩ (.node 426503015 ⟨3,4,false,p2051,b2051⟩ (.node 340736894 ⟨3,4,false,p2002,b2002⟩ (.node 254970773 ⟨3,4,false,p1921,b1921⟩ .empty .empty) .empty) (.node 512269136 ⟨3,4,false,p2052,b2052⟩ .empty .empty)) (.node 855333620 ⟨3,4,false,p2103,b2103⟩ (.node 769567499 ⟨3,4,false,p2102,b2102⟩ .empty .empty) (.node 941099741 ⟨3,4,false,p2104,b2104⟩ .empty .empty))) (.node 1541462588 ⟨3,4,false,p2669,b2669⟩ (.node 1284164225 ⟨3,4,false,p2459,b2459⟩ (.node 1198398104 ⟨3,4,false,p2282,b2282⟩ .empty .empty) (.node 1369930346 ⟨3,4,false,p2540,b2540⟩ .empty .empty)) (.node 1712994830 ⟨3,4,false,p2767,b2767⟩ (.node 1627228709 ⟨3,4,false,p2670,b2670⟩ .empty .empty) (.node 1798760951 ⟨3,4,false,p2768,b2768⟩ .empty .empty))))
theorem b1920 : SubtreeBound4 4 4 false p1920 :=
  checkPartition4_sound d1920 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part056
