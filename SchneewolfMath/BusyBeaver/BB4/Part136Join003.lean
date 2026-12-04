import SchneewolfMath.BusyBeaver.BB4.Part136Join000
import SchneewolfMath.BusyBeaver.BB4.Part136Join001
import SchneewolfMath.BusyBeaver.BB4.Part136Join002
import SchneewolfMath.BusyBeaver.BB4.Part136Tree000
import SchneewolfMath.BusyBeaver.BB4.Part136Tree001
import SchneewolfMath.BusyBeaver.BB4.Part136Tree002
import SchneewolfMath.BusyBeaver.BB4.Part136Tree003
import SchneewolfMath.BusyBeaver.BB4.Part136Tree004
import SchneewolfMath.BusyBeaver.BB4.Part136Tree005
import SchneewolfMath.BusyBeaver.BB4.Part136Tree006
import SchneewolfMath.BusyBeaver.BB4.Part136Tree007
import SchneewolfMath.BusyBeaver.BB4.Part136Tree008
import SchneewolfMath.BusyBeaver.BB4.Part136Tree009
import SchneewolfMath.BusyBeaver.BB4.Part136Tree010
import SchneewolfMath.BusyBeaver.BB4.Part136Tree011
import SchneewolfMath.BusyBeaver.BB4.Part136Tree012
import SchneewolfMath.BusyBeaver.BB4.Part136Tree013
import SchneewolfMath.BusyBeaver.BB4.Part136Tree014
import SchneewolfMath.BusyBeaver.BB4.Part136Tree015
import SchneewolfMath.BusyBeaver.BB4.Part136Tree016
import SchneewolfMath.BusyBeaver.BB4.Part136Tree018
import SchneewolfMath.BusyBeaver.BB4.Part136Tree021
import SchneewolfMath.BusyBeaver.BB4.Part136Tree022
import SchneewolfMath.BusyBeaver.BB4.Part136Tree024
import SchneewolfMath.BusyBeaver.BB4.Part136Tree025
import SchneewolfMath.BusyBeaver.BB4.Part136Tree028
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part136
noncomputable def p3 : PartialMachine 4 := unpackPartial4 18868644
noncomputable def d3 : SubtreeDB4 := (.node 18979776 ⟨3,3,false,p284,b284⟩ (.node 18933471 ⟨3,3,false,p104,b104⟩ (.node 18905688 ⟨3,3,false,p6,b6⟩ (.node 18896427 ⟨3,3,false,p5,b5⟩ (.node 18887166 ⟨3,3,false,p4,b4⟩ .empty .empty) .empty) (.node 18914949 ⟨3,4,false,p7,b7⟩ .empty .empty)) (.node 18951993 ⟨3,3,false,p186,b186⟩ (.node 18942732 ⟨3,3,false,p185,b185⟩ .empty .empty) (.node 18961254 ⟨3,4,false,p187,b187⟩ .empty .empty))) (.node 19026081 ⟨3,3,false,p480,b480⟩ (.node 18998298 ⟨3,3,false,p366,b366⟩ (.node 18989037 ⟨3,3,false,p365,b365⟩ .empty .empty) (.node 19007559 ⟨3,4,false,p367,b367⟩ .empty .empty)) (.node 19044603 ⟨3,3,false,p562,b562⟩ (.node 19035342 ⟨3,3,false,p561,b561⟩ .empty .empty) (.node 19053864 ⟨3,4,false,p563,b563⟩ .empty .empty))))
theorem b3 : SubtreeBound4 4 3 false p3 :=
  checkPartition4_sound d3 _ _ _ _ (by decide +kernel)
noncomputable def p692 : PartialMachine 4 := unpackPartial4 22952745
noncomputable def d692 : SubtreeDB4 := (.node 1052146197 ⟨3,4,false,p845,b845⟩ (.node 623315592 ⟨3,4,false,p841,b841⟩ (.node 366017229 ⟨3,4,false,p791,b791⟩ (.node 280251108 ⟨3,4,false,p742,b742⟩ (.node 194484987 ⟨3,4,false,p693,b693⟩ .empty .empty) .empty) (.node 451783350 ⟨3,4,false,p792,b792⟩ .empty .empty)) (.node 794847834 ⟨3,4,false,p843,b843⟩ (.node 709081713 ⟨3,4,false,p842,b842⟩ .empty .empty) (.node 880613955 ⟨3,4,false,p844,b844⟩ .empty .empty))) (.node 1480976802 ⟨3,4,false,p1297,b1297⟩ (.node 1223678439 ⟨3,4,false,p1183,b1183⟩ (.node 1137912318 ⟨3,4,false,p1070,b1070⟩ .empty .empty) (.node 1309444560 ⟨3,4,false,p1184,b1184⟩ .empty .empty)) (.node 1652509044 ⟨3,4,false,p1299,b1299⟩ (.node 1566742923 ⟨3,4,false,p1298,b1298⟩ .empty .empty) (.node 1738275165 ⟨3,4,false,p1460,b1460⟩ .empty .empty))))
theorem b692 : SubtreeBound4 4 4 false p692 :=
  checkPartition4_sound d692 _ _ _ _ (by decide +kernel)
noncomputable def p1464 : PartialMachine 4 := unpackPartial4 43373250
noncomputable def d1464 : SubtreeDB4 := (.node 1072566702 ⟨3,4,false,p1521,b1521⟩ (.node 643736097 ⟨3,4,false,p1517,b1517⟩ (.node 386437734 ⟨3,4,false,p1467,b1467⟩ (.node 300671613 ⟨3,4,false,p1466,b1466⟩ (.node 214905492 ⟨3,4,false,p1465,b1465⟩ .empty .empty) .empty) (.node 472203855 ⟨3,4,false,p1468,b1468⟩ .empty .empty)) (.node 815268339 ⟨3,4,false,p1519,b1519⟩ (.node 729502218 ⟨3,4,false,p1518,b1518⟩ .empty .empty) (.node 901034460 ⟨3,4,false,p1520,b1520⟩ .empty .empty))) (.node 1501397307 ⟨3,4,false,p1845,b1845⟩ (.node 1244098944 ⟨3,4,false,p1651,b1651⟩ (.node 1158332823 ⟨3,4,false,p1650,b1650⟩ .empty .empty) (.node 1329865065 ⟨3,4,false,p1732,b1732⟩ .empty .empty)) (.node 1672929549 ⟨3,4,false,p1847,b1847⟩ (.node 1587163428 ⟨3,4,false,p1846,b1846⟩ .empty .empty) (.node 1758695670 ⟨3,4,false,p2024,b2024⟩ .empty .empty))))
theorem b1464 : SubtreeBound4 4 4 false p1464 :=
  checkPartition4_sound d1464 _ _ _ _ (by decide +kernel)
noncomputable def p2025 : PartialMachine 4 := unpackPartial4 51541452
noncomputable def d2025 : SubtreeDB4 := (.node 51652584 ⟨3,3,false,p2450,b2450⟩ (.node 51606279 ⟨3,3,false,p2350,b2350⟩ (.node 51578496 ⟨3,3,false,p2108,b2108⟩ (.node 51569235 ⟨3,3,false,p2107,b2107⟩ (.node 51559974 ⟨3,3,false,p2026,b2026⟩ .empty .empty) .empty) (.node 51587757 ⟨3,4,false,p2189,b2189⟩ .empty .empty)) (.node 51624801 ⟨3,3,false,p2352,b2352⟩ (.node 51615540 ⟨3,3,false,p2351,b2351⟩ .empty .empty) (.node 51634062 ⟨3,4,false,p2353,b2353⟩ .empty .empty))) (.node 51698889 ⟨3,3,false,p2822,b2822⟩ (.node 51671106 ⟨3,3,false,p2532,b2532⟩ (.node 51661845 ⟨3,3,false,p2531,b2531⟩ .empty .empty) (.node 51680367 ⟨3,4,false,p2613,b2613⟩ .empty .empty)) (.node 51717411 ⟨3,3,false,p2824,b2824⟩ (.node 51708150 ⟨3,3,false,p2823,b2823⟩ .empty .empty) (.node 51726672 ⟨3,4,false,p2905,b2905⟩ .empty .empty))))
theorem b2025 : SubtreeBound4 4 3 false p2025 :=
  checkPartition4_sound d2025 _ _ _ _ (by decide +kernel)
noncomputable def p3051 : PartialMachine 4 := unpackPartial4 59709654
noncomputable def d3051 : SubtreeDB4 := (.node 59820786 ⟨3,3,false,p3396,b3396⟩ (.node 59774481 ⟨3,3,false,p3152,b3152⟩ (.node 59746698 ⟨3,3,false,p3054,b3054⟩ (.node 59737437 ⟨3,3,false,p3053,b3053⟩ (.node 59728176 ⟨3,3,false,p3052,b3052⟩ .empty .empty) .empty) (.node 59755959 ⟨3,4,false,p3055,b3055⟩ .empty .empty)) (.node 59793003 ⟨3,3,false,p3234,b3234⟩ (.node 59783742 ⟨3,3,false,p3233,b3233⟩ .empty .empty) (.node 59802264 ⟨3,4,false,p3235,b3235⟩ .empty .empty))) (.node 59867091 ⟨3,3,false,p3592,b3592⟩ (.node 59839308 ⟨3,3,false,p3478,b3478⟩ (.node 59830047 ⟨3,3,false,p3477,b3477⟩ .empty .empty) (.node 59848569 ⟨3,4,false,p3479,b3479⟩ .empty .empty)) (.node 59885613 ⟨3,3,false,p3674,b3674⟩ (.node 59876352 ⟨3,3,false,p3673,b3673⟩ .empty .empty) (.node 59894874 ⟨3,4,false,p3675,b3675⟩ .empty .empty))))
theorem b3051 : SubtreeBound4 4 3 false p3051 :=
  checkPartition4_sound d3051 _ _ _ _ (by decide +kernel)
noncomputable def p3868 : PartialMachine 4 := unpackPartial4 63793755
noncomputable def d3868 : SubtreeDB4 := (.node 1092987207 ⟨3,4,false,p4293,b4293⟩ (.node 664156602 ⟨3,4,false,p4081,b4081⟩ (.node 406858239 ⟨3,4,false,p3999,b3999⟩ (.node 321092118 ⟨3,4,false,p3950,b3950⟩ (.node 235325997 ⟨3,4,false,p3869,b3869⟩ .empty .empty) .empty) (.node 492624360 ⟨3,4,false,p4000,b4000⟩ .empty .empty)) (.node 835688844 ⟨3,4,false,p4211,b4211⟩ (.node 749922723 ⟨3,4,false,p4162,b4162⟩ .empty .empty) (.node 921454965 ⟨3,4,false,p4212,b4212⟩ .empty .empty))) (.node 1521817812 ⟨3,4,false,p4729,b4729⟩ (.node 1264519449 ⟨3,4,false,p4631,b4631⟩ (.node 1178753328 ⟨3,4,false,p4518,b4518⟩ .empty .empty) (.node 1350285570 ⟨3,4,false,p4632,b4632⟩ .empty .empty)) (.node 1693350054 ⟨3,4,false,p5003,b5003⟩ (.node 1607583933 ⟨3,4,false,p4874,b4874⟩ .empty .empty) (.node 1779116175 ⟨3,4,false,p5196,b5196⟩ .empty .empty))))
theorem b3868 : SubtreeBound4 4 4 false p3868 :=
  checkPartition4_sound d3868 _ _ _ _ (by decide +kernel)
noncomputable def p5295 : PartialMachine 4 := unpackPartial4 80130159
noncomputable def d5295 : SubtreeDB4 := (.node 80241291 ⟨3,3,false,p5672,b5672⟩ (.node 80194986 ⟨3,3,false,p5492,b5492⟩ (.node 80167203 ⟨3,3,false,p5298,b5298⟩ (.node 80157942 ⟨3,3,false,p5297,b5297⟩ (.node 80148681 ⟨3,3,false,p5296,b5296⟩ .empty .empty) .empty) (.node 80176464 ⟨3,4,false,p5299,b5299⟩ .empty .empty)) (.node 80213508 ⟨3,3,false,p5574,b5574⟩ (.node 80204247 ⟨3,3,false,p5573,b5573⟩ .empty .empty) (.node 80222769 ⟨3,4,false,p5575,b5575⟩ .empty .empty))) (.node 80287596 ⟨3,3,false,p5996,b5996⟩ (.node 80259813 ⟨3,3,false,p5754,b5754⟩ (.node 80250552 ⟨3,3,false,p5753,b5753⟩ .empty .empty) (.node 80269074 ⟨3,4,false,p5755,b5755⟩ .empty .empty)) (.node 80306118 ⟨3,3,false,p6078,b6078⟩ (.node 80296857 ⟨3,3,false,p6077,b6077⟩ .empty .empty) (.node 80315379 ⟨3,4,false,p6079,b6079⟩ .empty .empty))))
theorem b5295 : SubtreeBound4 4 3 false p5295 :=
  checkPartition4_sound d5295 _ _ _ _ (by decide +kernel)
noncomputable def p6208 : PartialMachine 4 := unpackPartial4 84214260
noncomputable def d6208 : SubtreeDB4 := (.node 1113407712 ⟨3,4,false,p6441,b6441⟩ (.node 684577107 ⟨3,4,false,p6437,b6437⟩ (.node 427278744 ⟨3,4,false,p6355,b6355⟩ (.node 341512623 ⟨3,4,false,p6290,b6290⟩ (.node 255746502 ⟨3,4,false,p6209,b6209⟩ .empty .empty) .empty) (.node 513044865 ⟨3,4,false,p6356,b6356⟩ .empty .empty)) (.node 856109349 ⟨3,4,false,p6439,b6439⟩ (.node 770343228 ⟨3,4,false,p6438,b6438⟩ .empty .empty) (.node 941875470 ⟨3,4,false,p6440,b6440⟩ .empty .empty))) (.node 1542238317 ⟨3,4,false,p7069,b7069⟩ (.node 1284939954 ⟨3,4,false,p6795,b6795⟩ (.node 1199173833 ⟨3,4,false,p6634,b6634⟩ .empty .empty) (.node 1370706075 ⟨3,4,false,p6908,b6908⟩ .empty .empty)) (.node 1713770559 ⟨3,4,false,p7071,b7071⟩ (.node 1628004438 ⟨3,4,false,p7070,b7070⟩ .empty .empty) (.node 1799536680 ⟨3,4,false,p7248,b7248⟩ .empty .empty))))
theorem b6208 : SubtreeBound4 4 4 false p6208 :=
  checkPartition4_sound d6208 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part136
