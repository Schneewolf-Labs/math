import SchneewolfMath.BusyBeaver.BB4.Part154Join000
import SchneewolfMath.BusyBeaver.BB4.Part154Join001
import SchneewolfMath.BusyBeaver.BB4.Part154Join002
import SchneewolfMath.BusyBeaver.BB4.Part154Join003
import SchneewolfMath.BusyBeaver.BB4.Part154Join004
import SchneewolfMath.BusyBeaver.BB4.Part154Tree000
import SchneewolfMath.BusyBeaver.BB4.Part154Tree001
import SchneewolfMath.BusyBeaver.BB4.Part154Tree002
import SchneewolfMath.BusyBeaver.BB4.Part154Tree003
import SchneewolfMath.BusyBeaver.BB4.Part154Tree004
import SchneewolfMath.BusyBeaver.BB4.Part154Tree005
import SchneewolfMath.BusyBeaver.BB4.Part154Tree006
import SchneewolfMath.BusyBeaver.BB4.Part154Tree007
import SchneewolfMath.BusyBeaver.BB4.Part154Tree009
import SchneewolfMath.BusyBeaver.BB4.Part154Tree010
import SchneewolfMath.BusyBeaver.BB4.Part154Tree011
import SchneewolfMath.BusyBeaver.BB4.Part154Tree015
import SchneewolfMath.BusyBeaver.BB4.Part154Tree017
import SchneewolfMath.BusyBeaver.BB4.Part154Tree018
import SchneewolfMath.BusyBeaver.BB4.Part154Tree020
import SchneewolfMath.BusyBeaver.BB4.Part154Tree021
import SchneewolfMath.BusyBeaver.BB4.Part154Tree022
import SchneewolfMath.BusyBeaver.BB4.Part154Tree023
import SchneewolfMath.BusyBeaver.BB4.Part154Tree024
import SchneewolfMath.BusyBeaver.BB4.Part154Tree025
import SchneewolfMath.BusyBeaver.BB4.Part154Tree026
import SchneewolfMath.BusyBeaver.BB4.Part154Tree028
import SchneewolfMath.BusyBeaver.BB4.Part154Tree029
import SchneewolfMath.BusyBeaver.BB4.Part154Tree030
import SchneewolfMath.BusyBeaver.BB4.Part154Tree031
import SchneewolfMath.BusyBeaver.BB4.Part154Tree032
import SchneewolfMath.BusyBeaver.BB4.Part154Tree033
import SchneewolfMath.BusyBeaver.BB4.Part154Tree034
import SchneewolfMath.BusyBeaver.BB4.Part154Tree036
import SchneewolfMath.BusyBeaver.BB4.Part154Tree037
import SchneewolfMath.BusyBeaver.BB4.Part154Tree045
import SchneewolfMath.BusyBeaver.BB4.Part154Tree046
import SchneewolfMath.BusyBeaver.BB4.Part154Tree047
import SchneewolfMath.BusyBeaver.BB4.Part154Tree048
import SchneewolfMath.BusyBeaver.BB4.Part154Tree049
import SchneewolfMath.BusyBeaver.BB4.Part154Tree050
import SchneewolfMath.BusyBeaver.BB4.Part154Tree051
import SchneewolfMath.BusyBeaver.BB4.Part154Tree053
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part154
noncomputable def p1 : PartialMachine 4 := unpackPartial4 8173911
noncomputable def d1 : SubtreeDB4 := (.node 10507683 ⟨3,3,false,p474,b474⟩ (.node 9535278 ⟨3,3,false,p278,b278⟩ (.node 8951835 ⟨3,3,false,p84,b84⟩ (.node 8757354 ⟨3,3,false,p3,b3⟩ (.node 8562873 ⟨3,3,false,p2,b2⟩ .empty .empty) .empty) (.node 9146316 ⟨3,4,false,p85,b85⟩ .empty .empty)) (.node 9924240 ⟨3,3,false,p360,b360⟩ (.node 9729759 ⟨3,3,false,p279,b279⟩ .empty .empty) (.node 10118721 ⟨3,4,false,p361,b361⟩ .empty .empty))) (.node 11480088 ⟨3,3,false,p750,b750⟩ (.node 10896645 ⟨3,3,false,p556,b556⟩ (.node 10702164 ⟨3,3,false,p475,b475⟩ .empty .empty) (.node 11091126 ⟨3,4,false,p557,b557⟩ .empty .empty)) (.node 11869050 ⟨3,3,false,p752,b752⟩ (.node 11674569 ⟨3,3,false,p751,b751⟩ .empty .empty) (.node 12063531 ⟨3,4,false,p753,b753⟩ .empty .empty))))
theorem b1 : SubtreeBound4 4 3 false p1 :=
  checkPartition4_sound d1 _ _ _ _ (by decide +kernel)
noncomputable def p866 : PartialMachine 4 := unpackPartial4 12258012
noncomputable def d866 : SubtreeDB4 := (.node 12369144 ⟨3,3,false,p1291,b1291⟩ (.node 12322839 ⟨3,3,false,p1111,b1111⟩ (.node 12295056 ⟨3,3,false,p869,b869⟩ (.node 12285795 ⟨3,3,false,p868,b868⟩ (.node 12276534 ⟨3,3,false,p867,b867⟩ .empty .empty) .empty) (.node 12304317 ⟨3,4,false,p950,b950⟩ .empty .empty)) (.node 12341361 ⟨3,3,false,p1113,b1113⟩ (.node 12332100 ⟨3,3,false,p1112,b1112⟩ .empty .empty) (.node 12350622 ⟨3,4,false,p1194,b1194⟩ .empty .empty))) (.node 12415449 ⟨3,3,false,p1567,b1567⟩ (.node 12387666 ⟨3,3,false,p1293,b1293⟩ (.node 12378405 ⟨3,3,false,p1292,b1292⟩ .empty .empty) (.node 12396927 ⟨3,4,false,p1374,b1374⟩ .empty .empty)) (.node 12433971 ⟨3,3,false,p1569,b1569⟩ (.node 12424710 ⟨3,3,false,p1568,b1568⟩ .empty .empty) (.node 12443232 ⟨3,4,false,p1650,b1650⟩ .empty .empty))))
theorem b866 : SubtreeBound4 4 3 false p866 :=
  checkPartition4_sound d866 _ _ _ _ (by decide +kernel)
noncomputable def p1763 : PartialMachine 4 := unpackPartial4 16342113
noncomputable def d1763 : SubtreeDB4 := (.node 18675885 ⟨3,3,false,p2124,b2124⟩ (.node 17703480 ⟨3,3,false,p1944,b1944⟩ (.node 17120037 ⟨3,3,false,p1846,b1846⟩ (.node 16925556 ⟨3,3,false,p1765,b1765⟩ (.node 16731075 ⟨3,3,false,p1764,b1764⟩ .empty .empty) .empty) (.node 17314518 ⟨3,4,false,p1847,b1847⟩ .empty .empty)) (.node 18092442 ⟨3,3,false,p2026,b2026⟩ (.node 17897961 ⟨3,3,false,p1945,b1945⟩ .empty .empty) (.node 18286923 ⟨3,4,false,p2027,b2027⟩ .empty .empty))) (.node 19648290 ⟨3,3,false,p2448,b2448⟩ (.node 19064847 ⟨3,3,false,p2286,b2286⟩ (.node 18870366 ⟨3,3,false,p2205,b2205⟩ .empty .empty) (.node 19259328 ⟨3,4,false,p2287,b2287⟩ .empty .empty)) (.node 20037252 ⟨3,3,false,p2450,b2450⟩ (.node 19842771 ⟨3,3,false,p2449,b2449⟩ .empty .empty) (.node 20231733 ⟨3,4,false,p2451,b2451⟩ .empty .empty))))
theorem b1763 : SubtreeBound4 4 3 false p1763 :=
  checkPartition4_sound d1763 _ _ _ _ (by decide +kernel)
noncomputable def p2548 : PartialMachine 4 := unpackPartial4 20426214
noncomputable def d2548 : SubtreeDB4 := (.node 21633488706 ⟨3,4,false,p3421,b3421⟩ (.node 12628046001 ⟨3,4,false,p2985,b2985⟩ (.node 7224780378 ⟨3,4,false,p2679,b2679⟩ (.node 5423691837 ⟨3,4,false,p2550,b2550⟩ (.node 3622603296 ⟨3,4,false,p2549,b2549⟩ .empty .empty) .empty) (.node 9025868919 ⟨3,4,false,p2840,b2840⟩ .empty .empty)) (.node 16230223083 ⟨3,4,false,p3131,b3131⟩ (.node 14429134542 ⟨3,4,false,p2986,b2986⟩ .empty .empty) (.node 18031311624 ⟨3,4,false,p3276,b3276⟩ .empty .empty))) (.node 30638931411 ⟨3,4,false,p4017,b4017⟩ (.node 25235665788 ⟨3,4,false,p3663,b3663⟩ (.node 23434577247 ⟨3,4,false,p3550,b3550⟩ .empty .empty) (.node 27036754329 ⟨3,4,false,p3840,b3840⟩ .empty .empty)) (.node 34241108493 ⟨3,4,false,p4019,b4019⟩ (.node 32440019952 ⟨3,4,false,p4018,b4018⟩ .empty .empty) (.node 36042197034 ⟨3,4,false,p4148,b4148⟩ .empty .empty))))
theorem b2548 : SubtreeBound4 4 4 false p2548 :=
  checkPartition4_sound d2548 _ _ _ _ (by decide +kernel)
noncomputable def p4294 : PartialMachine 4 := unpackPartial4 32678517
noncomputable def d4294 : SubtreeDB4 := (.node 32789649 ⟨3,3,false,p4783,b4783⟩ (.node 32743344 ⟨3,3,false,p4571,b4571⟩ (.node 32715561 ⟨3,3,false,p4377,b4377⟩ (.node 32706300 ⟨3,3,false,p4376,b4376⟩ (.node 32697039 ⟨3,3,false,p4295,b4295⟩ .empty .empty) .empty) (.node 32724822 ⟨3,4,false,p4378,b4378⟩ .empty .empty)) (.node 32761866 ⟨3,3,false,p4573,b4573⟩ (.node 32752605 ⟨3,3,false,p4572,b4572⟩ .empty .empty) (.node 32771127 ⟨3,4,false,p4654,b4654⟩ .empty .empty))) (.node 32835954 ⟨3,3,false,p5091,b5091⟩ (.node 32808171 ⟨3,3,false,p4785,b4785⟩ (.node 32798910 ⟨3,3,false,p4784,b4784⟩ .empty .empty) (.node 32817432 ⟨3,4,false,p4866,b4866⟩ .empty .empty)) (.node 32854476 ⟨3,3,false,p5093,b5093⟩ (.node 32845215 ⟨3,3,false,p5092,b5092⟩ .empty .empty) (.node 32863737 ⟨3,4,false,p5174,b5174⟩ .empty .empty))))
theorem b4294 : SubtreeBound4 4 3 false p4294 :=
  checkPartition4_sound d4294 _ _ _ _ (by decide +kernel)
noncomputable def p5287 : PartialMachine 4 := unpackPartial4 36762618
noncomputable def d5287 : SubtreeDB4 := (.node 39096390 ⟨3,3,false,p5632,b5632⟩ (.node 38123985 ⟨3,3,false,p5420,b5420⟩ (.node 37540542 ⟨3,3,false,p5290,b5290⟩ (.node 37346061 ⟨3,3,false,p5289,b5289⟩ (.node 37151580 ⟨3,3,false,p5288,b5288⟩ .empty .empty) .empty) (.node 37735023 ⟨3,4,false,p5291,b5291⟩ .empty .empty)) (.node 38512947 ⟨3,3,false,p5502,b5502⟩ (.node 38318466 ⟨3,3,false,p5421,b5421⟩ .empty .empty) (.node 38707428 ⟨3,4,false,p5503,b5503⟩ .empty .empty))) (.node 40068795 ⟨3,3,false,p6004,b6004⟩ (.node 39485352 ⟨3,3,false,p5794,b5794⟩ (.node 39290871 ⟨3,3,false,p5713,b5713⟩ .empty .empty) (.node 39679833 ⟨3,4,false,p5795,b5795⟩ .empty .empty)) (.node 40457757 ⟨3,3,false,p6006,b6006⟩ (.node 40263276 ⟨3,3,false,p6005,b6005⟩ .empty .empty) (.node 40652238 ⟨3,4,false,p6007,b6007⟩ .empty .empty))))
theorem b5287 : SubtreeBound4 4 3 false p5287 :=
  checkPartition4_sound d5287 _ _ _ _ (by decide +kernel)
noncomputable def p6104 : PartialMachine 4 := unpackPartial4 40846719
noncomputable def d6104 : SubtreeDB4 := (.node 1070040171 ⟨3,4,false,p6593,b6593⟩ (.node 641209566 ⟨3,4,false,p6365,b6365⟩ (.node 383911203 ⟨3,4,false,p6107,b6107⟩ (.node 298145082 ⟨3,4,false,p6106,b6106⟩ (.node 212378961 ⟨3,4,false,p6105,b6105⟩ .empty .empty) .empty) (.node 469677324 ⟨3,4,false,p6220,b6220⟩ .empty .empty)) (.node 812741808 ⟨3,4,false,p6495,b6495⟩ (.node 726975687 ⟨3,4,false,p6366,b6366⟩ .empty .empty) (.node 898507929 ⟨3,4,false,p6592,b6592⟩ .empty .empty))) (.node 1498870776 ⟨3,4,false,p7237,b7237⟩ (.node 1241572413 ⟨3,4,false,p6883,b6883⟩ (.node 1155806292 ⟨3,4,false,p6706,b6706⟩ .empty .empty) (.node 1327338534 ⟨3,4,false,p7060,b7060⟩ .empty .empty)) (.node 1670403018 ⟨3,4,false,p7239,b7239⟩ (.node 1584636897 ⟨3,4,false,p7238,b7238⟩ .empty .empty) (.node 1756169139 ⟨3,4,false,p7352,b7352⟩ .empty .empty))))
theorem b6104 : SubtreeBound4 4 4 false p6104 :=
  checkPartition4_sound d6104 _ _ _ _ (by decide +kernel)
noncomputable def p7354 : PartialMachine 4 := unpackPartial4 53099022
noncomputable def d7354 : SubtreeDB4 := (.node 53210154 ⟨3,3,false,p7923,b7923⟩ (.node 53163849 ⟨3,3,false,p7647,b7647⟩ (.node 53136066 ⟨3,3,false,p7357,b7357⟩ (.node 53126805 ⟨3,3,false,p7356,b7356⟩ (.node 53117544 ⟨3,3,false,p7355,b7355⟩ .empty .empty) .empty) (.node 53145327 ⟨3,4,false,p7438,b7438⟩ .empty .empty)) (.node 53182371 ⟨3,3,false,p7729,b7729⟩ (.node 53173110 ⟨3,3,false,p7728,b7728⟩ .empty .empty) (.node 53191632 ⟨3,4,false,p7730,b7730⟩ .empty .empty))) (.node 53256459 ⟨3,3,false,p8183,b8183⟩ (.node 53228676 ⟨3,3,false,p7925,b7925⟩ (.node 53219415 ⟨3,3,false,p7924,b7924⟩ .empty .empty) (.node 53237937 ⟨3,4,false,p8006,b8006⟩ .empty .empty)) (.node 53274981 ⟨3,3,false,p8265,b8265⟩ (.node 53265720 ⟨3,3,false,p8264,b8264⟩ .empty .empty) (.node 53284242 ⟨3,4,false,p8266,b8266⟩ .empty .empty))))
theorem b7354 : SubtreeBound4 4 3 false p7354 :=
  checkPartition4_sound d7354 _ _ _ _ (by decide +kernel)
noncomputable def p8427 : PartialMachine 4 := unpackPartial4 57183123
noncomputable def d8427 : SubtreeDB4 := (.node 59516895 ⟨3,3,false,p8980,b8980⟩ (.node 58544490 ⟨3,3,false,p8672,b8672⟩ (.node 57961047 ⟨3,3,false,p8510,b8510⟩ (.node 57766566 ⟨3,3,false,p8429,b8429⟩ (.node 57572085 ⟨3,3,false,p8428,b8428⟩ .empty .empty) .empty) (.node 58155528 ⟨3,4,false,p8511,b8511⟩ .empty .empty)) (.node 58933452 ⟨3,3,false,p8754,b8754⟩ (.node 58738971 ⟨3,3,false,p8673,b8673⟩ .empty .empty) (.node 59127933 ⟨3,4,false,p8755,b8755⟩ .empty .empty))) (.node 60489300 ⟨3,3,false,p9272,b9272⟩ (.node 59905857 ⟨3,3,false,p9142,b9142⟩ (.node 59711376 ⟨3,3,false,p9061,b9061⟩ .empty .empty) (.node 60100338 ⟨3,4,false,p9143,b9143⟩ .empty .empty)) (.node 60878262 ⟨3,3,false,p9354,b9354⟩ (.node 60683781 ⟨3,3,false,p9273,b9273⟩ .empty .empty) (.node 61072743 ⟨3,4,false,p9355,b9355⟩ .empty .empty))))
theorem b8427 : SubtreeBound4 4 3 false p8427 :=
  checkPartition4_sound d8427 _ _ _ _ (by decide +kernel)
noncomputable def p9564 : PartialMachine 4 := unpackPartial4 61267224
noncomputable def d9564 : SubtreeDB4 := (.node 21674329716 ⟨3,4,false,p10693,b10693⟩ (.node 12668887011 ⟨3,4,false,p10081,b10081⟩ (.node 7265621388 ⟨3,4,false,p9695,b9695⟩ (.node 5464532847 ⟨3,4,false,p9566,b9566⟩ (.node 3663444306 ⟨3,4,false,p9565,b9565⟩ .empty .empty) .empty) (.node 9066709929 ⟨3,4,false,p9904,b9904⟩ .empty .empty)) (.node 16271064093 ⟨3,4,false,p10355,b10355⟩ (.node 14469975552 ⟨3,4,false,p10210,b10210⟩ .empty .empty) (.node 18072152634 ⟨3,4,false,p10548,b10548⟩ .empty .empty))) (.node 30679772421 ⟨3,4,false,p11209,b11209⟩ (.node 25276506798 ⟨3,4,false,p10903,b10903⟩ (.node 23475418257 ⟨3,4,false,p10822,b10822⟩ .empty .empty) (.node 27077595339 ⟨3,4,false,p11080,b11080⟩ .empty .empty)) (.node 34281949503 ⟨3,4,false,p11435,b11435⟩ (.node 32480860962 ⟨3,4,false,p11306,b11306⟩ .empty .empty) (.node 36083038044 ⟨3,4,false,p11436,b11436⟩ .empty .empty))))
theorem b9564 : SubtreeBound4 4 4 false p9564 :=
  checkPartition4_sound d9564 _ _ _ _ (by decide +kernel)
noncomputable def p11551 : PartialMachine 4 := unpackPartial4 77603628
noncomputable def d11551 : SubtreeDB4 := (.node 79937400 ⟨3,3,false,p11976,b11976⟩ (.node 78964995 ⟨3,3,false,p11796,b11796⟩ (.node 78381552 ⟨3,3,false,p11634,b11634⟩ (.node 78187071 ⟨3,3,false,p11553,b11553⟩ (.node 77992590 ⟨3,3,false,p11552,b11552⟩ .empty .empty) .empty) (.node 78576033 ⟨3,4,false,p11635,b11635⟩ .empty .empty)) (.node 79353957 ⟨3,3,false,p11878,b11878⟩ (.node 79159476 ⟨3,3,false,p11797,b11797⟩ .empty .empty) (.node 79548438 ⟨3,4,false,p11879,b11879⟩ .empty .empty))) (.node 80909805 ⟨3,3,false,p12220,b12220⟩ (.node 80326362 ⟨3,3,false,p12058,b12058⟩ (.node 80131881 ⟨3,3,false,p11977,b11977⟩ .empty .empty) (.node 80520843 ⟨3,4,false,p12059,b12059⟩ .empty .empty)) (.node 81298767 ⟨3,3,false,p12222,b12222⟩ (.node 81104286 ⟨3,3,false,p12221,b12221⟩ .empty .empty) (.node 81493248 ⟨3,4,false,p12223,b12223⟩ .empty .empty))))
theorem b11551 : SubtreeBound4 4 3 false p11551 :=
  checkPartition4_sound d11551 _ _ _ _ (by decide +kernel)
noncomputable def p12320 : PartialMachine 4 := unpackPartial4 81687729
noncomputable def d12320 : SubtreeDB4 := (.node 1110881181 ⟨3,4,false,p12889,b12889⟩ (.node 682050576 ⟨3,4,false,p12693,b12693⟩ (.node 424752213 ⟨3,4,false,p12563,b12563⟩ (.node 338986092 ⟨3,4,false,p12434,b12434⟩ (.node 253219971 ⟨3,4,false,p12321,b12321⟩ .empty .empty) .empty) (.node 510518334 ⟨3,4,false,p12564,b12564⟩ .empty .empty)) (.node 853582818 ⟨3,4,false,p12807,b12807⟩ (.node 767816697 ⟨3,4,false,p12694,b12694⟩ .empty .empty) (.node 939348939 ⟨3,4,false,p12888,b12888⟩ .empty .empty))) (.node 1539711786 ⟨3,4,false,p13373,b13373⟩ (.node 1282413423 ⟨3,4,false,p13067,b13067⟩ (.node 1196647302 ⟨3,4,false,p12890,b12890⟩ .empty .empty) (.node 1368179544 ⟨3,4,false,p13228,b13228⟩ .empty .empty)) (.node 1711244028 ⟨3,4,false,p13375,b13375⟩ (.node 1625477907 ⟨3,4,false,p13374,b13374⟩ .empty .empty) (.node 1797010149 ⟨3,4,false,p13488,b13488⟩ .empty .empty))))
theorem b12320 : SubtreeBound4 4 4 false p12320 :=
  checkPartition4_sound d12320 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part154
