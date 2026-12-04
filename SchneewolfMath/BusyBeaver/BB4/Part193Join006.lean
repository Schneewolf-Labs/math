import SchneewolfMath.BusyBeaver.BB4.Part193Join000
import SchneewolfMath.BusyBeaver.BB4.Part193Join001
import SchneewolfMath.BusyBeaver.BB4.Part193Join002
import SchneewolfMath.BusyBeaver.BB4.Part193Join003
import SchneewolfMath.BusyBeaver.BB4.Part193Join004
import SchneewolfMath.BusyBeaver.BB4.Part193Join005
import SchneewolfMath.BusyBeaver.BB4.Part193Tree000
import SchneewolfMath.BusyBeaver.BB4.Part193Tree002
import SchneewolfMath.BusyBeaver.BB4.Part193Tree003
import SchneewolfMath.BusyBeaver.BB4.Part193Tree004
import SchneewolfMath.BusyBeaver.BB4.Part193Tree009
import SchneewolfMath.BusyBeaver.BB4.Part193Tree011
import SchneewolfMath.BusyBeaver.BB4.Part193Tree022
import SchneewolfMath.BusyBeaver.BB4.Part193Tree023
import SchneewolfMath.BusyBeaver.BB4.Part193Tree025
import SchneewolfMath.BusyBeaver.BB4.Part193Tree026
import SchneewolfMath.BusyBeaver.BB4.Part193Tree029
import SchneewolfMath.BusyBeaver.BB4.Part193Tree030
import SchneewolfMath.BusyBeaver.BB4.Part193Tree034
import SchneewolfMath.BusyBeaver.BB4.Part193Tree035
import SchneewolfMath.BusyBeaver.BB4.Part193Tree036
import SchneewolfMath.BusyBeaver.BB4.Part193Tree037
import SchneewolfMath.BusyBeaver.BB4.Part193Tree044
import SchneewolfMath.BusyBeaver.BB4.Part193Tree046
import SchneewolfMath.BusyBeaver.BB4.Part193Tree051
import SchneewolfMath.BusyBeaver.BB4.Part193Tree062
import SchneewolfMath.BusyBeaver.BB4.Part193Tree064
import SchneewolfMath.BusyBeaver.BB4.Part193Tree065
import SchneewolfMath.BusyBeaver.BB4.Part193Tree066
import SchneewolfMath.BusyBeaver.BB4.Part193Tree067
import SchneewolfMath.BusyBeaver.BB4.Part193Tree069
import SchneewolfMath.BusyBeaver.BB4.Part193Tree070
import SchneewolfMath.BusyBeaver.BB4.Part193Tree071
import SchneewolfMath.BusyBeaver.BB4.Part193Tree074
import SchneewolfMath.BusyBeaver.BB4.Part193Tree077
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def p2 : PartialMachine 4 := unpackPartial4 2342232
noncomputable def d2 : SubtreeDB4 := (.node 2453364 ⟨3,3,false,p555,b555⟩ (.node 2407059 ⟨3,3,false,p247,b247⟩ (.node 2379276 ⟨3,3,false,p5,b5⟩ (.node 2370015 ⟨3,3,false,p4,b4⟩ (.node 2360754 ⟨3,3,false,p3,b3⟩ .empty .empty) .empty) (.node 2388537 ⟨3,4,false,p86,b86⟩ .empty .empty)) (.node 2425581 ⟨3,3,false,p329,b329⟩ (.node 2416320 ⟨3,3,false,p248,b248⟩ .empty .empty) (.node 2434842 ⟨3,4,false,p410,b410⟩ .empty .empty))) (.node 2499669 ⟨3,3,false,p895,b895⟩ (.node 2471886 ⟨3,3,false,p637,b637⟩ (.node 2462625 ⟨3,3,false,p556,b556⟩ .empty .empty) (.node 2481147 ⟨3,4,false,p718,b718⟩ .empty .empty)) (.node 2518191 ⟨3,3,false,p977,b977⟩ (.node 2508930 ⟨3,3,false,p896,b896⟩ .empty .empty) (.node 2527452 ⟨3,4,false,p978,b978⟩ .empty .empty))))
theorem b2 : SubtreeBound4 4 3 false p2 :=
  checkPartition4_sound d2 _ _ _ _ (by decide +kernel)
noncomputable def p1155 : PartialMachine 4 := unpackPartial4 2342253
noncomputable def d1155 : SubtreeDB4 := (.node 51351465 ⟨3,3,false,p1980,b1980⟩ (.node 30930960 ⟨3,3,false,p1528,b1528⟩ (.node 18678657 ⟨3,3,false,p1238,b1238⟩ (.node 14594556 ⟨3,3,false,p1157,b1157⟩ (.node 10510455 ⟨3,3,false,p1156,b1156⟩ .empty .empty) .empty) (.node 22762758 ⟨3,4,false,p1319,b1319⟩ .empty .empty)) (.node 39099162 ⟨3,3,false,p1690,b1690⟩ (.node 35015061 ⟨3,3,false,p1609,b1609⟩ .empty .empty) (.node 43183263 ⟨3,4,false,p1771,b1771⟩ .empty .empty))) (.node 71771970 ⟨3,3,false,p2432,b2432⟩ (.node 59519667 ⟨3,3,false,p2142,b2142⟩ (.node 55435566 ⟨3,3,false,p2061,b2061⟩ .empty .empty) (.node 63603768 ⟨3,4,false,p2223,b2223⟩ .empty .empty)) (.node 79940172 ⟨3,3,false,p2514,b2514⟩ (.node 75856071 ⟨3,3,false,p2513,b2513⟩ .empty .empty) (.node 84024273 ⟨3,4,false,p2595,b2595⟩ .empty .empty))))
theorem b1155 : SubtreeBound4 4 3 false p1155 :=
  checkPartition4_sound d1155 _ _ _ _ (by decide +kernel)
noncomputable def p2820 : PartialMachine 4 := unpackPartial4 2342274
noncomputable def d2820 : SubtreeDB4 := (.node 21615404766 ⟨3,4,false,p4141,b4141⟩ (.node 12609962061 ⟨3,4,false,p3369,b3369⟩ (.node 7206696438 ⟨3,4,false,p2999,b2999⟩ (.node 5405607897 ⟨3,4,false,p2822,b2822⟩ (.node 3604519356 ⟨3,4,false,p2821,b2821⟩ .empty .empty) .empty) (.node 9007784979 ⟨3,4,false,p3224,b3224⟩ .empty .empty)) (.node 16212139143 ⟨3,4,false,p3755,b3755⟩ (.node 14411050602 ⟨3,4,false,p3546,b3546⟩ .empty .empty) (.node 18013227684 ⟨3,4,false,p3980,b3980⟩ .empty .empty))) (.node 30620847471 ⟨3,4,false,p4977,b4977⟩ (.node 25217581848 ⟨3,4,false,p4559,b4559⟩ (.node 23416493307 ⟨3,4,false,p4334,b4334⟩ .empty .empty) (.node 27018670389 ⟨3,4,false,p4800,b4800⟩ .empty .empty)) (.node 34223024553 ⟨3,4,false,p5267,b5267⟩ (.node 32421936012 ⟨3,4,false,p5106,b5106⟩ .empty .empty) (.node 36024113094 ⟨3,4,false,p5460,b5460⟩ .empty .empty))))
theorem b2820 : SubtreeBound4 4 4 false p2820 :=
  checkPartition4_sound d2820 _ _ _ _ (by decide +kernel)
noncomputable def p5622 : PartialMachine 4 := unpackPartial4 2342337
noncomputable def d5622 : SubtreeDB4 := (.node 2453469 ⟨3,3,false,p5919,b5919⟩ (.node 2407164 ⟨3,3,false,p5835,b5835⟩ (.node 2379381 ⟨3,3,false,p5625,b5625⟩ (.node 2370120 ⟨3,3,false,p5624,b5624⟩ (.node 2360859 ⟨3,3,false,p5623,b5623⟩ .empty .empty) .empty) (.node 2388642 ⟨3,4,false,p5706,b5706⟩ .empty .empty)) (.node 2425686 ⟨3,3,false,p5837,b5837⟩ (.node 2416425 ⟨3,3,false,p5836,b5836⟩ .empty .empty) (.node 2434947 ⟨3,4,false,p5838,b5838⟩ .empty .empty))) (.node 2499774 ⟨3,3,false,p6291,b6291⟩ (.node 2471991 ⟨3,3,false,p6001,b6001⟩ (.node 2462730 ⟨3,3,false,p5920,b5920⟩ .empty .empty) (.node 2481252 ⟨3,4,false,p6082,b6082⟩ .empty .empty)) (.node 2518296 ⟨3,3,false,p6293,b6293⟩ (.node 2509035 ⟨3,3,false,p6292,b6292⟩ .empty .empty) (.node 2527557 ⟨3,4,false,p6294,b6294⟩ .empty .empty))))
theorem b5622 : SubtreeBound4 4 3 false p5622 :=
  checkPartition4_sound d5622 _ _ _ _ (by decide +kernel)
noncomputable def p6391 : PartialMachine 4 := unpackPartial4 2342358
noncomputable def d6391 : SubtreeDB4 := (.node 51351570 ⟨3,3,false,p6832,b6832⟩ (.node 30931065 ⟨3,3,false,p6636,b6636⟩ (.node 18678762 ⟨3,3,false,p6394,b6394⟩ (.node 14594661 ⟨3,3,false,p6393,b6393⟩ (.node 10510560 ⟨3,3,false,p6392,b6392⟩ .empty .empty) .empty) (.node 22762863 ⟨3,4,false,p6475,b6475⟩ .empty .empty)) (.node 39099267 ⟨3,3,false,p6638,b6638⟩ (.node 35015166 ⟨3,3,false,p6637,b6637⟩ .empty .empty) (.node 43183368 ⟨3,4,false,p6719,b6719⟩ .empty .empty))) (.node 71772075 ⟨3,3,false,p7332,b7332⟩ (.node 59519772 ⟨3,3,false,p6994,b6994⟩ (.node 55435671 ⟨3,3,false,p6913,b6913⟩ .empty .empty) (.node 63603873 ⟨3,4,false,p7075,b7075⟩ .empty .empty)) (.node 79940277 ⟨3,3,false,p7334,b7334⟩ (.node 75856176 ⟨3,3,false,p7333,b7333⟩ .empty .empty) (.node 84024378 ⟨3,4,false,p7335,b7335⟩ .empty .empty))))
theorem b6391 : SubtreeBound4 4 3 false p6391 :=
  checkPartition4_sound d6391 _ _ _ _ (by decide +kernel)
noncomputable def p7464 : PartialMachine 4 := unpackPartial4 2342379
noncomputable def d7464 : SubtreeDB4 := (.node 21615404871 ⟨3,4,false,p7921,b7921⟩ (.node 12609962166 ⟨3,4,false,p7693,b7693⟩ (.node 7206696543 ⟨3,4,false,p7467,b7467⟩ (.node 5405608002 ⟨3,4,false,p7466,b7466⟩ (.node 3604519461 ⟨3,4,false,p7465,b7465⟩ .empty .empty) .empty) (.node 9007785084 ⟨3,4,false,p7580,b7580⟩ .empty .empty)) (.node 16212139248 ⟨3,4,false,p7695,b7695⟩ (.node 14411050707 ⟨3,4,false,p7694,b7694⟩ .empty .empty) (.node 18013227789 ⟨3,4,false,p7824,b7824⟩ .empty .empty))) (.node 30620847576 ⟨3,4,false,p8533,b8533⟩ (.node 25217581953 ⟨3,4,false,p8211,b8211⟩ (.node 23416493412 ⟨3,4,false,p8034,b8034⟩ .empty .empty) (.node 27018670494 ⟨3,4,false,p8356,b8356⟩ .empty .empty)) (.node 34223024658 ⟨3,4,false,p8535,b8535⟩ (.node 32421936117 ⟨3,4,false,p8534,b8534⟩ .empty .empty) (.node 36024113199 ⟨3,4,false,p8536,b8536⟩ .empty .empty))))
theorem b7464 : SubtreeBound4 4 4 false p7464 :=
  checkPartition4_sound d7464 _ _ _ _ (by decide +kernel)
noncomputable def p8633 : PartialMachine 4 := unpackPartial4 2342421
noncomputable def d8633 : SubtreeDB4 := (.node 2453553 ⟨3,3,false,p9138,b9138⟩ (.node 2407248 ⟨3,3,false,p8846,b8846⟩ (.node 2379465 ⟨3,3,false,p8636,b8636⟩ (.node 2370204 ⟨3,3,false,p8635,b8635⟩ (.node 2360943 ⟨3,3,false,p8634,b8634⟩ .empty .empty) .empty) (.node 2388726 ⟨3,4,false,p8717,b8717⟩ .empty .empty)) (.node 2425770 ⟨3,3,false,p8848,b8848⟩ (.node 2416509 ⟨3,3,false,p8847,b8847⟩ .empty .empty) (.node 2435031 ⟨3,4,false,p8929,b8929⟩ .empty .empty))) (.node 2499858 ⟨3,3,false,p9462,b9462⟩ (.node 2472075 ⟨3,3,false,p9220,b9220⟩ (.node 2462814 ⟨3,3,false,p9139,b9139⟩ .empty .empty) (.node 2481336 ⟨3,4,false,p9301,b9301⟩ .empty .empty)) (.node 2518380 ⟨3,3,false,p9464,b9464⟩ (.node 2509119 ⟨3,3,false,p9463,b9463⟩ .empty .empty) (.node 2527641 ⟨3,4,false,p9545,b9545⟩ .empty .empty))))
theorem b8633 : SubtreeBound4 4 3 false p8633 :=
  checkPartition4_sound d8633 _ _ _ _ (by decide +kernel)
noncomputable def p9754 : PartialMachine 4 := unpackPartial4 2342442
noncomputable def d9754 : SubtreeDB4 := (.node 2453574 ⟨3,3,false,p10723,b10723⟩ (.node 2407269 ⟨3,3,false,p10223,b10223⟩ (.node 2379486 ⟨3,3,false,p9917,b9917⟩ (.node 2370225 ⟨3,3,false,p9836,b9836⟩ (.node 2360964 ⟨3,3,false,p9755,b9755⟩ .empty .empty) .empty) (.node 2388747 ⟨3,4,false,p9998,b9998⟩ .empty .empty)) (.node 2425791 ⟨3,3,false,p10385,b10385⟩ (.node 2416530 ⟨3,3,false,p10304,b10304⟩ .empty .empty) (.node 2435052 ⟨3,4,false,p10466,b10466⟩ .empty .empty))) (.node 2499879 ⟨3,3,false,p11175,b11175⟩ (.node 2472096 ⟨3,3,false,p10885,b10885⟩ (.node 2462835 ⟨3,3,false,p10804,b10804⟩ .empty .empty) (.node 2481357 ⟨3,4,false,p10966,b10966⟩ .empty .empty)) (.node 2518401 ⟨3,3,false,p11177,b11177⟩ (.node 2509140 ⟨3,3,false,p11176,b11176⟩ .empty .empty) (.node 2527662 ⟨3,4,false,p11258,b11258⟩ .empty .empty))))
theorem b9754 : SubtreeBound4 4 3 false p9754 :=
  checkPartition4_sound d9754 _ _ _ _ (by decide +kernel)
noncomputable def p11499 : PartialMachine 4 := unpackPartial4 2342463
noncomputable def d11499 : SubtreeDB4 := (.node 51351675 ⟨3,3,false,p12388,b12388⟩ (.node 30931170 ⟨3,3,false,p11888,b11888⟩ (.node 18678867 ⟨3,3,false,p11582,b11582⟩ (.node 14594766 ⟨3,3,false,p11501,b11501⟩ (.node 10510665 ⟨3,3,false,p11500,b11500⟩ .empty .empty) .empty) (.node 22762968 ⟨3,4,false,p11663,b11663⟩ .empty .empty)) (.node 39099372 ⟨3,3,false,p12050,b12050⟩ (.node 35015271 ⟨3,3,false,p11969,b11969⟩ .empty .empty) (.node 43183473 ⟨3,4,false,p12131,b12131⟩ .empty .empty))) (.node 71772180 ⟨3,3,false,p12840,b12840⟩ (.node 59519877 ⟨3,3,false,p12550,b12550⟩ (.node 55435776 ⟨3,3,false,p12469,b12469⟩ .empty .empty) (.node 63603978 ⟨3,4,false,p12631,b12631⟩ .empty .empty)) (.node 79940382 ⟨3,3,false,p12922,b12922⟩ (.node 75856281 ⟨3,3,false,p12841,b12841⟩ .empty .empty) (.node 84024483 ⟨3,4,false,p12923,b12923⟩ .empty .empty))))
theorem b11499 : SubtreeBound4 4 3 false p11499 :=
  checkPartition4_sound d11499 _ _ _ _ (by decide +kernel)
noncomputable def p13164 : PartialMachine 4 := unpackPartial4 2342484
noncomputable def d13164 : SubtreeDB4 := (.node 21615404976 ⟨3,4,false,p14741,b14741⟩ (.node 12609962271 ⟨3,4,false,p13985,b13985⟩ (.node 7206696648 ⟨3,4,false,p13583,b13583⟩ (.node 5405608107 ⟨3,4,false,p13406,b13406⟩ (.node 3604519566 ⟨3,4,false,p13165,b13165⟩ .empty .empty) .empty) (.node 9007785189 ⟨3,4,false,p13808,b13808⟩ .empty .empty)) (.node 16212139353 ⟨3,4,false,p14387,b14387⟩ (.node 14411050812 ⟨3,4,false,p14146,b14146⟩ .empty .empty) (.node 18013227894 ⟨3,4,false,p14612,b14612⟩ .empty .empty))) (.node 30620847681 ⟨3,4,false,p15609,b15609⟩ (.node 25217582058 ⟨3,4,false,p15207,b15207⟩ (.node 23416493517 ⟨3,4,false,p14966,b14966⟩ .empty .empty) (.node 27018670599 ⟨3,4,false,p15448,b15448⟩ .empty .empty)) (.node 34223024763 ⟨3,4,false,p15803,b15803⟩ (.node 32421936222 ⟨3,4,false,p15610,b15610⟩ .empty .empty) (.node 36024113304 ⟨3,4,false,p16012,b16012⟩ .empty .empty))))
theorem b13164 : SubtreeBound4 4 4 false p13164 :=
  checkPartition4_sound d13164 _ _ _ _ (by decide +kernel)
noncomputable def p16126 : PartialMachine 4 := unpackPartial4 2342547
noncomputable def d16126 : SubtreeDB4 := (.node 2453679 ⟨3,3,false,p16439,b16439⟩ (.node 2407374 ⟨3,3,false,p16355,b16355⟩ (.node 2379591 ⟨3,3,false,p16129,b16129⟩ (.node 2370330 ⟨3,3,false,p16128,b16128⟩ (.node 2361069 ⟨3,3,false,p16127,b16127⟩ .empty .empty) .empty) (.node 2388852 ⟨3,4,false,p16210,b16210⟩ .empty .empty)) (.node 2425896 ⟨3,3,false,p16357,b16357⟩ (.node 2416635 ⟨3,3,false,p16356,b16356⟩ .empty .empty) (.node 2435157 ⟨3,4,false,p16358,b16358⟩ .empty .empty))) (.node 2499984 ⟨3,3,false,p16811,b16811⟩ (.node 2472201 ⟨3,3,false,p16521,b16521⟩ (.node 2462940 ⟨3,3,false,p16440,b16440⟩ .empty .empty) (.node 2481462 ⟨3,4,false,p16602,b16602⟩ .empty .empty)) (.node 2518506 ⟨3,3,false,p16813,b16813⟩ (.node 2509245 ⟨3,3,false,p16812,b16812⟩ .empty .empty) (.node 2527767 ⟨3,4,false,p16814,b16814⟩ .empty .empty))))
theorem b16126 : SubtreeBound4 4 3 false p16126 :=
  checkPartition4_sound d16126 _ _ _ _ (by decide +kernel)
noncomputable def p16911 : PartialMachine 4 := unpackPartial4 2342568
noncomputable def d16911 : SubtreeDB4 := (.node 51351780 ⟨3,3,false,p17432,b17432⟩ (.node 30931275 ⟨3,3,false,p17252,b17252⟩ (.node 18678972 ⟨3,3,false,p16994,b16994⟩ (.node 14594871 ⟨3,3,false,p16913,b16913⟩ (.node 10510770 ⟨3,3,false,p16912,b16912⟩ .empty .empty) .empty) (.node 22763073 ⟨3,4,false,p17075,b17075⟩ .empty .empty)) (.node 39099477 ⟨3,3,false,p17254,b17254⟩ (.node 35015376 ⟨3,3,false,p17253,b17253⟩ .empty .empty) (.node 43183578 ⟨3,4,false,p17335,b17335⟩ .empty .empty))) (.node 71772285 ⟨3,3,false,p17804,b17804⟩ (.node 59519982 ⟨3,3,false,p17514,b17514⟩ (.node 55435881 ⟨3,3,false,p17433,b17433⟩ .empty .empty) (.node 63604083 ⟨3,4,false,p17595,b17595⟩ .empty .empty)) (.node 79940487 ⟨3,3,false,p17806,b17806⟩ (.node 75856386 ⟨3,3,false,p17805,b17805⟩ .empty .empty) (.node 84024588 ⟨3,4,false,p17807,b17807⟩ .empty .empty))))
theorem b16911 : SubtreeBound4 4 3 false p16911 :=
  checkPartition4_sound d16911 _ _ _ _ (by decide +kernel)
noncomputable def p17920 : PartialMachine 4 := unpackPartial4 2342589
noncomputable def d17920 : SubtreeDB4 := (.node 21615405081 ⟨3,4,false,p18681,b18681⟩ (.node 12609962376 ⟨3,4,false,p18469,b18469⟩ (.node 7206696753 ⟨3,4,false,p18179,b18179⟩ (.node 5405608212 ⟨3,4,false,p18034,b18034⟩ (.node 3604519671 ⟨3,4,false,p17921,b17921⟩ .empty .empty) .empty) (.node 9007785294 ⟨3,4,false,p18372,b18372⟩ .empty .empty)) (.node 16212139458 ⟨3,4,false,p18471,b18471⟩ (.node 14411050917 ⟨3,4,false,p18470,b18470⟩ .empty .empty) (.node 18013227999 ⟨3,4,false,p18600,b18600⟩ .empty .empty))) (.node 30620847786 ⟨3,4,false,p19277,b19277⟩ (.node 25217582163 ⟨3,4,false,p18875,b18875⟩ (.node 23416493622 ⟨3,4,false,p18682,b18682⟩ .empty .empty) (.node 27018670704 ⟨3,4,false,p19116,b19116⟩ .empty .empty)) (.node 34223024868 ⟨3,4,false,p19279,b19279⟩ (.node 32421936327 ⟨3,4,false,p19278,b19278⟩ .empty .empty) (.node 36024113409 ⟨3,4,false,p19280,b19280⟩ .empty .empty))))
theorem b17920 : SubtreeBound4 4 4 false p17920 :=
  checkPartition4_sound d17920 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part193
