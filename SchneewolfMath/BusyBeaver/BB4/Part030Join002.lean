import SchneewolfMath.BusyBeaver.BB4.Part030Join000
import SchneewolfMath.BusyBeaver.BB4.Part030Join001
import SchneewolfMath.BusyBeaver.BB4.Part030Tree000
import SchneewolfMath.BusyBeaver.BB4.Part030Tree001
import SchneewolfMath.BusyBeaver.BB4.Part030Tree002
import SchneewolfMath.BusyBeaver.BB4.Part030Tree003
import SchneewolfMath.BusyBeaver.BB4.Part030Tree004
import SchneewolfMath.BusyBeaver.BB4.Part030Tree006
import SchneewolfMath.BusyBeaver.BB4.Part030Tree007
import SchneewolfMath.BusyBeaver.BB4.Part030Tree008
import SchneewolfMath.BusyBeaver.BB4.Part030Tree009
import SchneewolfMath.BusyBeaver.BB4.Part030Tree011
import SchneewolfMath.BusyBeaver.BB4.Part030Tree012
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part030
noncomputable def p4 : PartialMachine 4 := unpackPartial4 22952735
noncomputable def d4 : SubtreeDB4 := (.node 1052146187 ⟨3,4,false,p13,b13⟩ (.node 623315582 ⟨3,4,false,p9,b9⟩ (.node 366017219 ⟨3,4,false,p7,b7⟩ (.node 280251098 ⟨3,4,false,p6,b6⟩ (.node 194484977 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 451783340 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 794847824 ⟨3,4,false,p11,b11⟩ (.node 709081703 ⟨3,4,false,p10,b10⟩ .empty .empty) (.node 880613945 ⟨3,4,false,p12,b12⟩ .empty .empty))) (.node 1480976792 ⟨3,4,false,p81,b81⟩ (.node 1223678429 ⟨3,4,false,p79,b79⟩ (.node 1137912308 ⟨3,4,false,p78,b78⟩ .empty .empty) (.node 1309444550 ⟨3,4,false,p80,b80⟩ .empty .empty)) (.node 1652509034 ⟨3,4,false,p83,b83⟩ (.node 1566742913 ⟨3,4,false,p82,b82⟩ .empty .empty) (.node 1738275155 ⟨3,4,false,p196,b196⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p200 : PartialMachine 4 := unpackPartial4 43373240
noncomputable def d200 : SubtreeDB4 := (.node 1072566692 ⟨3,4,false,p209,b209⟩ (.node 643736087 ⟨3,4,false,p205,b205⟩ (.node 386437724 ⟨3,4,false,p203,b203⟩ (.node 300671603 ⟨3,4,false,p202,b202⟩ (.node 214905482 ⟨3,4,false,p201,b201⟩ .empty .empty) .empty) (.node 472203845 ⟨3,4,false,p204,b204⟩ .empty .empty)) (.node 815268329 ⟨3,4,false,p207,b207⟩ (.node 729502208 ⟨3,4,false,p206,b206⟩ .empty .empty) (.node 901034450 ⟨3,4,false,p208,b208⟩ .empty .empty))) (.node 1501397297 ⟨3,4,false,p309,b309⟩ (.node 1244098934 ⟨3,4,false,p259,b259⟩ (.node 1158332813 ⟨3,4,false,p258,b258⟩ .empty .empty) (.node 1329865055 ⟨3,4,false,p308,b308⟩ .empty .empty)) (.node 1672929539 ⟨3,4,false,p311,b311⟩ (.node 1587163418 ⟨3,4,false,p310,b310⟩ .empty .empty) (.node 1758695660 ⟨3,4,false,p456,b456⟩ .empty .empty))))
theorem b200 : SubtreeBound4 4 4 false p200 :=
  checkPartition4_sound d200 _ _ _ _ (by decide +kernel)
noncomputable def p457 : PartialMachine 4 := unpackPartial4 51541442
noncomputable def d457 : SubtreeDB4 := (.node 51652574 ⟨3,3,false,p530,b530⟩ (.node 51606269 ⟨3,3,false,p478,b478⟩ (.node 51578486 ⟨3,3,false,p460,b460⟩ (.node 51569225 ⟨3,3,false,p459,b459⟩ (.node 51559964 ⟨3,3,false,p458,b458⟩ .empty .empty) .empty) (.node 51587747 ⟨3,4,false,p461,b461⟩ .empty .empty)) (.node 51624791 ⟨3,3,false,p480,b480⟩ (.node 51615530 ⟨3,3,false,p479,b479⟩ .empty .empty) (.node 51634052 ⟨3,4,false,p481,b481⟩ .empty .empty))) (.node 51698879 ⟨3,3,false,p646,b646⟩ (.node 51671096 ⟨3,3,false,p532,b532⟩ (.node 51661835 ⟨3,3,false,p531,b531⟩ .empty .empty) (.node 51680357 ⟨3,4,false,p533,b533⟩ .empty .empty)) (.node 51717401 ⟨3,3,false,p648,b648⟩ (.node 51708140 ⟨3,3,false,p647,b647⟩ .empty .empty) (.node 51726662 ⟨3,4,false,p729,b729⟩ .empty .empty))))
theorem b457 : SubtreeBound4 4 3 false p457 :=
  checkPartition4_sound d457 _ _ _ _ (by decide +kernel)
noncomputable def p860 : PartialMachine 4 := unpackPartial4 63793745
noncomputable def d860 : SubtreeDB4 := (.node 1092987197 ⟨3,4,false,p997,b997⟩ (.node 664156592 ⟨3,4,false,p865,b865⟩ (.node 406858229 ⟨3,4,false,p863,b863⟩ (.node 321092108 ⟨3,4,false,p862,b862⟩ (.node 235325987 ⟨3,4,false,p861,b861⟩ .empty .empty) .empty) (.node 492624350 ⟨3,4,false,p864,b864⟩ .empty .empty)) (.node 835688834 ⟨3,4,false,p947,b947⟩ (.node 749922713 ⟨3,4,false,p914,b914⟩ .empty .empty) (.node 921454955 ⟨3,4,false,p948,b948⟩ .empty .empty))) (.node 1521817802 ⟨3,4,false,p1113,b1113⟩ (.node 1264519439 ⟨3,4,false,p1111,b1111⟩ (.node 1178753318 ⟨3,4,false,p1110,b1110⟩ .empty .empty) (.node 1350285560 ⟨3,4,false,p1112,b1112⟩ .empty .empty)) (.node 1693350044 ⟨3,4,false,p1323,b1323⟩ (.node 1607583923 ⟨3,4,false,p1226,b1226⟩ .empty .empty) (.node 1779116165 ⟨3,4,false,p1468,b1468⟩ .empty .empty))))
theorem b860 : SubtreeBound4 4 4 false p860 :=
  checkPartition4_sound d860 _ _ _ _ (by decide +kernel)
noncomputable def p1567 : PartialMachine 4 := unpackPartial4 80130149
noncomputable def d1567 : SubtreeDB4 := (.node 80241281 ⟨3,3,false,p1848,b1848⟩ (.node 80194976 ⟨3,3,false,p1668,b1668⟩ (.node 80167193 ⟨3,3,false,p1570,b1570⟩ (.node 80157932 ⟨3,3,false,p1569,b1569⟩ (.node 80148671 ⟨3,3,false,p1568,b1568⟩ .empty .empty) .empty) (.node 80176454 ⟨3,4,false,p1571,b1571⟩ .empty .empty)) (.node 80213498 ⟨3,3,false,p1750,b1750⟩ (.node 80204237 ⟨3,3,false,p1749,b1749⟩ .empty .empty) (.node 80222759 ⟨3,4,false,p1751,b1751⟩ .empty .empty))) (.node 80287586 ⟨3,3,false,p2044,b2044⟩ (.node 80259803 ⟨3,3,false,p1850,b1850⟩ (.node 80250542 ⟨3,3,false,p1849,b1849⟩ .empty .empty) (.node 80269064 ⟨3,4,false,p1851,b1851⟩ .empty .empty)) (.node 80306108 ⟨3,3,false,p2126,b2126⟩ (.node 80296847 ⟨3,3,false,p2125,b2125⟩ .empty .empty) (.node 80315369 ⟨3,4,false,p2127,b2127⟩ .empty .empty))))
theorem b1567 : SubtreeBound4 4 3 false p1567 :=
  checkPartition4_sound d1567 _ _ _ _ (by decide +kernel)
noncomputable def p2256 : PartialMachine 4 := unpackPartial4 84214250
noncomputable def d2256 : SubtreeDB4 := (.node 1113407702 ⟨3,4,false,p2425,b2425⟩ (.node 684577097 ⟨3,4,false,p2421,b2421⟩ (.node 427278734 ⟨3,4,false,p2371,b2371⟩ (.node 341512613 ⟨3,4,false,p2322,b2322⟩ (.node 255746492 ⟨3,4,false,p2257,b2257⟩ .empty .empty) .empty) (.node 513044855 ⟨3,4,false,p2372,b2372⟩ .empty .empty)) (.node 856109339 ⟨3,4,false,p2423,b2423⟩ (.node 770343218 ⟨3,4,false,p2422,b2422⟩ .empty .empty) (.node 941875460 ⟨3,4,false,p2424,b2424⟩ .empty .empty))) (.node 1542238307 ⟨3,4,false,p2989,b2989⟩ (.node 1284939944 ⟨3,4,false,p2747,b2747⟩ (.node 1199173823 ⟨3,4,false,p2602,b2602⟩ .empty .empty) (.node 1370706065 ⟨3,4,false,p2860,b2860⟩ .empty .empty)) (.node 1713770549 ⟨3,4,false,p2991,b2991⟩ (.node 1628004428 ⟨3,4,false,p2990,b2990⟩ .empty .empty) (.node 1799536670 ⟨3,4,false,p3168,b3168⟩ .empty .empty))))
theorem b2256 : SubtreeBound4 4 4 false p2256 :=
  checkPartition4_sound d2256 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part030
