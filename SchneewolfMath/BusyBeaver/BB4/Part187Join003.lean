import SchneewolfMath.BusyBeaver.BB4.Part187Join000
import SchneewolfMath.BusyBeaver.BB4.Part187Join001
import SchneewolfMath.BusyBeaver.BB4.Part187Join002
import SchneewolfMath.BusyBeaver.BB4.Part187Tree000
import SchneewolfMath.BusyBeaver.BB4.Part187Tree001
import SchneewolfMath.BusyBeaver.BB4.Part187Tree002
import SchneewolfMath.BusyBeaver.BB4.Part187Tree003
import SchneewolfMath.BusyBeaver.BB4.Part187Tree004
import SchneewolfMath.BusyBeaver.BB4.Part187Tree005
import SchneewolfMath.BusyBeaver.BB4.Part187Tree006
import SchneewolfMath.BusyBeaver.BB4.Part187Tree007
import SchneewolfMath.BusyBeaver.BB4.Part187Tree009
import SchneewolfMath.BusyBeaver.BB4.Part187Tree010
import SchneewolfMath.BusyBeaver.BB4.Part187Tree011
import SchneewolfMath.BusyBeaver.BB4.Part187Tree012
import SchneewolfMath.BusyBeaver.BB4.Part187Tree013
import SchneewolfMath.BusyBeaver.BB4.Part187Tree015
import SchneewolfMath.BusyBeaver.BB4.Part187Tree018
import SchneewolfMath.BusyBeaver.BB4.Part187Tree019
import SchneewolfMath.BusyBeaver.BB4.Part187Tree020
import SchneewolfMath.BusyBeaver.BB4.Part187Tree021
import SchneewolfMath.BusyBeaver.BB4.Part187Tree023
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part187
noncomputable def p1 : PartialMachine 4 := unpackPartial4 8954523
noncomputable def d1 : SubtreeDB4 := (.node 8954775 ⟨3,3,false,p90,b90⟩ (.node 8954670 ⟨3,3,false,p54,b54⟩ (.node 8954607 ⟨3,3,false,p4,b4⟩ (.node 8954586 ⟨3,3,false,p3,b3⟩ (.node 8954565 ⟨3,3,false,p2,b2⟩ .empty .empty) .empty) (.node 8954628 ⟨3,4,false,p5,b5⟩ .empty .empty)) (.node 8954712 ⟨3,3,false,p56,b56⟩ (.node 8954691 ⟨3,3,false,p55,b55⟩ .empty .empty) (.node 8954733 ⟨3,4,false,p57,b57⟩ .empty .empty))) (.node 8954880 ⟨3,3,false,p302,b302⟩ (.node 8954817 ⟨3,3,false,p172,b172⟩ (.node 8954796 ⟨3,3,false,p171,b171⟩ .empty .empty) (.node 8954838 ⟨3,4,false,p173,b173⟩ .empty .empty)) (.node 8954922 ⟨3,3,false,p304,b304⟩ (.node 8954901 ⟨3,3,false,p303,b303⟩ .empty .empty) (.node 8954943 ⟨3,4,false,p305,b305⟩ .empty .empty))))
theorem b1 : SubtreeBound4 4 3 false p1 :=
  checkPartition4_sound d1 _ _ _ _ (by decide +kernel)
noncomputable def p402 : PartialMachine 4 := unpackPartial4 13038624
noncomputable def d402 : SubtreeDB4 := (.node 13149756 ⟨3,3,false,p475,b475⟩ (.node 13103451 ⟨3,3,false,p455,b455⟩ (.node 13075668 ⟨3,3,false,p405,b405⟩ (.node 13066407 ⟨3,3,false,p404,b404⟩ (.node 13057146 ⟨3,3,false,p403,b403⟩ .empty .empty) .empty) (.node 13084929 ⟨3,4,false,p406,b406⟩ .empty .empty)) (.node 13121973 ⟨3,3,false,p457,b457⟩ (.node 13112712 ⟨3,3,false,p456,b456⟩ .empty .empty) (.node 13131234 ⟨3,4,false,p458,b458⟩ .empty .empty))) (.node 13196061 ⟨3,3,false,p687,b687⟩ (.node 13168278 ⟨3,3,false,p557,b557⟩ (.node 13159017 ⟨3,3,false,p556,b556⟩ .empty .empty) (.node 13177539 ⟨3,4,false,p558,b558⟩ .empty .empty)) (.node 13214583 ⟨3,3,false,p689,b689⟩ (.node 13205322 ⟨3,3,false,p688,b688⟩ .empty .empty) (.node 13223844 ⟨3,4,false,p690,b690⟩ .empty .empty))))
theorem b402 : SubtreeBound4 4 3 false p402 :=
  checkPartition4_sound d402 _ _ _ _ (by decide +kernel)
noncomputable def p788 : PartialMachine 4 := unpackPartial4 21206826
noncomputable def d788 : SubtreeDB4 := (.node 21634269318 ⟨3,4,false,p941,b941⟩ (.node 12628826613 ⟨3,4,false,p873,b873⟩ (.node 7225560990 ⟨3,4,false,p839,b839⟩ (.node 5424472449 ⟨3,4,false,p790,b790⟩ (.node 3623383908 ⟨3,4,false,p789,b789⟩ .empty .empty) .empty) (.node 9026649531 ⟨3,4,false,p840,b840⟩ .empty .empty)) (.node 16231003695 ⟨3,4,false,p907,b907⟩ (.node 14429915154 ⟨3,4,false,p874,b874⟩ .empty .empty) (.node 18032092236 ⟨3,4,false,p908,b908⟩ .empty .empty))) (.node 30639712023 ⟨3,4,false,p1233,b1233⟩ (.node 25236446400 ⟨3,4,false,p1135,b1135⟩ (.node 23435357859 ⟨3,4,false,p1134,b1134⟩ .empty .empty) (.node 27037534941 ⟨3,4,false,p1136,b1136⟩ .empty .empty)) (.node 34241889105 ⟨3,4,false,p1235,b1235⟩ (.node 32440800564 ⟨3,4,false,p1234,b1234⟩ .empty .empty) (.node 36042977646 ⟨3,4,false,p1268,b1268⟩ .empty .empty))))
theorem b788 : SubtreeBound4 4 4 false p788 :=
  checkPartition4_sound d788 _ _ _ _ (by decide +kernel)
noncomputable def p1352 : PartialMachine 4 := unpackPartial4 41627331
noncomputable def d1352 : SubtreeDB4 := (.node 1070820783 ⟨3,4,false,p1393,b1393⟩ (.node 641990178 ⟨3,4,false,p1389,b1389⟩ (.node 384691815 ⟨3,4,false,p1355,b1355⟩ (.node 298925694 ⟨3,4,false,p1354,b1354⟩ (.node 213159573 ⟨3,4,false,p1353,b1353⟩ .empty .empty) .empty) (.node 470457936 ⟨3,4,false,p1356,b1356⟩ .empty .empty)) (.node 813522420 ⟨3,4,false,p1391,b1391⟩ (.node 727756299 ⟨3,4,false,p1390,b1390⟩ .empty .empty) (.node 899288541 ⟨3,4,false,p1392,b1392⟩ .empty .empty))) (.node 1499651388 ⟨3,4,false,p1653,b1653⟩ (.node 1242353025 ⟨3,4,false,p1523,b1523⟩ (.node 1156586904 ⟨3,4,false,p1522,b1522⟩ .empty .empty) (.node 1328119146 ⟨3,4,false,p1524,b1524⟩ .empty .empty)) (.node 1671183630 ⟨3,4,false,p1655,b1655⟩ (.node 1585417509 ⟨3,4,false,p1654,b1654⟩ .empty .empty) (.node 1756949751 ⟨3,4,false,p1656,b1656⟩ .empty .empty))))
theorem b1352 : SubtreeBound4 4 4 false p1352 :=
  checkPartition4_sound d1352 _ _ _ _ (by decide +kernel)
noncomputable def p1657 : PartialMachine 4 := unpackPartial4 49795533
noncomputable def d1657 : SubtreeDB4 := (.node 49795785 ⟨3,3,false,p2194,b2194⟩ (.node 49795680 ⟨3,3,false,p1886,b1886⟩ (.node 49795617 ⟨3,3,false,p1740,b1740⟩ (.node 49795596 ⟨3,3,false,p1659,b1659⟩ (.node 49795575 ⟨3,3,false,p1658,b1658⟩ .empty .empty) .empty) (.node 49795638 ⟨3,4,false,p1741,b1741⟩ .empty .empty)) (.node 49795722 ⟨3,3,false,p1968,b1968⟩ (.node 49795701 ⟨3,3,false,p1887,b1887⟩ .empty .empty) (.node 49795743 ⟨3,4,false,p2049,b2049⟩ .empty .empty))) (.node 49795890 ⟨3,3,false,p2438,b2438⟩ (.node 49795827 ⟨3,3,false,p2276,b2276⟩ (.node 49795806 ⟨3,3,false,p2275,b2275⟩ .empty .empty) (.node 49795848 ⟨3,4,false,p2277,b2277⟩ .empty .empty)) (.node 49795932 ⟨3,3,false,p2520,b2520⟩ (.node 49795911 ⟨3,3,false,p2439,b2439⟩ .empty .empty) (.node 49795953 ⟨3,4,false,p2521,b2521⟩ .empty .empty))))
theorem b1657 : SubtreeBound4 4 3 false p1657 :=
  checkPartition4_sound d1657 _ _ _ _ (by decide +kernel)
noncomputable def p2714 : PartialMachine 4 := unpackPartial4 53879634
noncomputable def d2714 : SubtreeDB4 := (.node 53990766 ⟨3,3,false,p3091,b3091⟩ (.node 53944461 ⟨3,3,false,p2911,b2911⟩ (.node 53916678 ⟨3,3,false,p2797,b2797⟩ (.node 53907417 ⟨3,3,false,p2796,b2796⟩ (.node 53898156 ⟨3,3,false,p2715,b2715⟩ .empty .empty) .empty) (.node 53925939 ⟨3,4,false,p2798,b2798⟩ .empty .empty)) (.node 53962983 ⟨3,3,false,p2993,b2993⟩ (.node 53953722 ⟨3,3,false,p2992,b2992⟩ .empty .empty) (.node 53972244 ⟨3,4,false,p2994,b2994⟩ .empty .empty))) (.node 54037071 ⟨3,3,false,p3303,b3303⟩ (.node 54009288 ⟨3,3,false,p3173,b3173⟩ (.node 54000027 ⟨3,3,false,p3172,b3172⟩ .empty .empty) (.node 54018549 ⟨3,4,false,p3174,b3174⟩ .empty .empty)) (.node 54055593 ⟨3,3,false,p3385,b3385⟩ (.node 54046332 ⟨3,3,false,p3384,b3384⟩ .empty .empty) (.node 54064854 ⟨3,4,false,p3386,b3386⟩ .empty .empty))))
theorem b2714 : SubtreeBound4 4 3 false p2714 :=
  checkPartition4_sound d2714 _ _ _ _ (by decide +kernel)
noncomputable def p3516 : PartialMachine 4 := unpackPartial4 62047836
noncomputable def d3516 : SubtreeDB4 := (.node 21675110328 ⟨3,4,false,p4325,b4325⟩ (.node 12669667623 ⟨3,4,false,p3873,b3873⟩ (.node 7266402000 ⟨3,4,false,p3807,b3807⟩ (.node 5465313459 ⟨3,4,false,p3678,b3678⟩ (.node 3664224918 ⟨3,4,false,p3517,b3517⟩ .empty .empty) .empty) (.node 9067490541 ⟨3,4,false,p3808,b3808⟩ .empty .empty)) (.node 16271844705 ⟨3,4,false,p4163,b4163⟩ (.node 14470756164 ⟨3,4,false,p4018,b4018⟩ .empty .empty) (.node 18072933246 ⟨3,4,false,p4276,b4276⟩ .empty .empty))) (.node 30680553033 ⟨3,4,false,p4649,b4649⟩ (.node 25277287410 ⟨3,4,false,p4551,b4551⟩ (.node 23476198869 ⟨3,4,false,p4550,b4550⟩ .empty .empty) (.node 27078375951 ⟨3,4,false,p4552,b4552⟩ .empty .empty)) (.node 34282730115 ⟨3,4,false,p4971,b4971⟩ (.node 32481641574 ⟨3,4,false,p4810,b4810⟩ .empty .empty) (.node 36083818656 ⟨3,4,false,p4972,b4972⟩ .empty .empty))))
theorem b3516 : SubtreeBound4 4 4 false p3516 :=
  checkPartition4_sound d3516 _ _ _ _ (by decide +kernel)
noncomputable def p5072 : PartialMachine 4 := unpackPartial4 82468341
noncomputable def d5072 : SubtreeDB4 := (.node 1111661793 ⟨3,4,false,p5385,b5385⟩ (.node 682831188 ⟨3,4,false,p5381,b5381⟩ (.node 425532825 ⟨3,4,false,p5299,b5299⟩ (.node 339766704 ⟨3,4,false,p5186,b5186⟩ (.node 254000583 ⟨3,4,false,p5073,b5073⟩ .empty .empty) .empty) (.node 511298946 ⟨3,4,false,p5300,b5300⟩ .empty .empty)) (.node 854363430 ⟨3,4,false,p5383,b5383⟩ (.node 768597309 ⟨3,4,false,p5382,b5382⟩ .empty .empty) (.node 940129551 ⟨3,4,false,p5384,b5384⟩ .empty .empty))) (.node 1540492398 ⟨3,4,false,p5965,b5965⟩ (.node 1283194035 ⟨3,4,false,p5739,b5739⟩ (.node 1197427914 ⟨3,4,false,p5562,b5562⟩ .empty .empty) (.node 1368960156 ⟨3,4,false,p5820,b5820⟩ .empty .empty)) (.node 1712024640 ⟨3,4,false,p5967,b5967⟩ (.node 1626258519 ⟨3,4,false,p5966,b5966⟩ .empty .empty) (.node 1797790761 ⟨3,4,false,p5968,b5968⟩ .empty .empty))))
theorem b5072 : SubtreeBound4 4 4 false p5072 :=
  checkPartition4_sound d5072 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part187
