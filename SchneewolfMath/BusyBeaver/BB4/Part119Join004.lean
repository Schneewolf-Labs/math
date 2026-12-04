import SchneewolfMath.BusyBeaver.BB4.Part119Join000
import SchneewolfMath.BusyBeaver.BB4.Part119Join001
import SchneewolfMath.BusyBeaver.BB4.Part119Join002
import SchneewolfMath.BusyBeaver.BB4.Part119Join003
import SchneewolfMath.BusyBeaver.BB4.Part119Tree000
import SchneewolfMath.BusyBeaver.BB4.Part119Tree001
import SchneewolfMath.BusyBeaver.BB4.Part119Tree002
import SchneewolfMath.BusyBeaver.BB4.Part119Tree003
import SchneewolfMath.BusyBeaver.BB4.Part119Tree004
import SchneewolfMath.BusyBeaver.BB4.Part119Tree005
import SchneewolfMath.BusyBeaver.BB4.Part119Tree006
import SchneewolfMath.BusyBeaver.BB4.Part119Tree007
import SchneewolfMath.BusyBeaver.BB4.Part119Tree008
import SchneewolfMath.BusyBeaver.BB4.Part119Tree009
import SchneewolfMath.BusyBeaver.BB4.Part119Tree010
import SchneewolfMath.BusyBeaver.BB4.Part119Tree011
import SchneewolfMath.BusyBeaver.BB4.Part119Tree014
import SchneewolfMath.BusyBeaver.BB4.Part119Tree015
import SchneewolfMath.BusyBeaver.BB4.Part119Tree016
import SchneewolfMath.BusyBeaver.BB4.Part119Tree017
import SchneewolfMath.BusyBeaver.BB4.Part119Tree019
import SchneewolfMath.BusyBeaver.BB4.Part119Tree020
import SchneewolfMath.BusyBeaver.BB4.Part119Tree022
import SchneewolfMath.BusyBeaver.BB4.Part119Tree023
import SchneewolfMath.BusyBeaver.BB4.Part119Tree024
import SchneewolfMath.BusyBeaver.BB4.Part119Tree025
import SchneewolfMath.BusyBeaver.BB4.Part119Tree026
import SchneewolfMath.BusyBeaver.BB4.Part119Tree028
import SchneewolfMath.BusyBeaver.BB4.Part119Tree029
import SchneewolfMath.BusyBeaver.BB4.Part119Tree031
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part119
noncomputable def p4 : PartialMachine 4 := unpackPartial4 58151601
noncomputable def d4 : SubtreeDB4 := (.node 1087345053 ⟨3,4,false,p237,b237⟩ (.node 658514448 ⟨3,4,false,p9,b9⟩ (.node 401216085 ⟨3,4,false,p7,b7⟩ (.node 315449964 ⟨3,4,false,p6,b6⟩ (.node 229683843 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 486982206 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 830046690 ⟨3,4,false,p187,b187⟩ (.node 744280569 ⟨3,4,false,p186,b186⟩ .empty .empty) (.node 915812811 ⟨3,4,false,p188,b188⟩ .empty .empty))) (.node 1516175658 ⟨3,4,false,p433,b433⟩ (.node 1258877295 ⟨3,4,false,p431,b431⟩ (.node 1173111174 ⟨3,4,false,p430,b430⟩ .empty .empty) (.node 1344643416 ⟨3,4,false,p432,b432⟩ .empty .empty)) (.node 1687707900 ⟨3,4,false,p627,b627⟩ (.node 1601941779 ⟨3,4,false,p626,b626⟩ .empty .empty) (.node 1773474021 ⟨3,4,false,p692,b692⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p821 : PartialMachine 4 := unpackPartial4 58540563
noncomputable def d821 : SubtreeDB4 := (.node 58540815 ⟨3,3,false,p958,b958⟩ (.node 58540710 ⟨3,3,false,p890,b890⟩ (.node 58540647 ⟨3,3,false,p824,b824⟩ (.node 58540626 ⟨3,3,false,p823,b823⟩ (.node 58540605 ⟨3,3,false,p822,b822⟩ .empty .empty) .empty) (.node 58540668 ⟨3,4,false,p825,b825⟩ .empty .empty)) (.node 58540752 ⟨3,3,false,p892,b892⟩ (.node 58540731 ⟨3,3,false,p891,b891⟩ .empty .empty) (.node 58540773 ⟨3,4,false,p893,b893⟩ .empty .empty))) (.node 58540920 ⟨3,3,false,p1266,b1266⟩ (.node 58540857 ⟨3,3,false,p1120,b1120⟩ (.node 58540836 ⟨3,3,false,p1039,b1039⟩ .empty .empty) (.node 58540878 ⟨3,4,false,p1121,b1121⟩ .empty .empty)) (.node 58540962 ⟨3,3,false,p1268,b1268⟩ (.node 58540941 ⟨3,3,false,p1267,b1267⟩ .empty .empty) (.node 58540983 ⟨3,4,false,p1269,b1269⟩ .empty .empty))))
theorem b821 : SubtreeBound4 4 3 false p821 :=
  checkPartition4_sound d821 _ _ _ _ (by decide +kernel)
noncomputable def p1414 : PartialMachine 4 := unpackPartial4 58735044
noncomputable def d1414 : SubtreeDB4 := (.node 58846176 ⟨3,3,false,p1503,b1503⟩ (.node 58799871 ⟨3,3,false,p1467,b1467⟩ (.node 58772088 ⟨3,3,false,p1417,b1417⟩ (.node 58762827 ⟨3,3,false,p1416,b1416⟩ (.node 58753566 ⟨3,3,false,p1415,b1415⟩ .empty .empty) .empty) (.node 58781349 ⟨3,4,false,p1418,b1418⟩ .empty .empty)) (.node 58818393 ⟨3,3,false,p1469,b1469⟩ (.node 58809132 ⟨3,3,false,p1468,b1468⟩ .empty .empty) (.node 58827654 ⟨3,4,false,p1470,b1470⟩ .empty .empty))) (.node 58892481 ⟨3,3,false,p1699,b1699⟩ (.node 58864698 ⟨3,3,false,p1585,b1585⟩ (.node 58855437 ⟨3,3,false,p1584,b1584⟩ .empty .empty) (.node 58873959 ⟨3,4,false,p1586,b1586⟩ .empty .empty)) (.node 58911003 ⟨3,3,false,p1781,b1781⟩ (.node 58901742 ⟨3,3,false,p1780,b1780⟩ .empty .empty) (.node 58920264 ⟨3,4,false,p1782,b1782⟩ .empty .empty))))
theorem b1414 : SubtreeBound4 4 3 false p1414 :=
  checkPartition4_sound d1414 _ _ _ _ (by decide +kernel)
noncomputable def p1928 : PartialMachine 4 := unpackPartial4 59124006
noncomputable def d1928 : SubtreeDB4 := (.node 21672186498 ⟨3,4,false,p2193,b2193⟩ (.node 12666743793 ⟨3,4,false,p2077,b2077⟩ (.node 7263478170 ⟨3,4,false,p1979,b1979⟩ (.node 5462389629 ⟨3,4,false,p1930,b1930⟩ (.node 3661301088 ⟨3,4,false,p1929,b1929⟩ .empty .empty) .empty) (.node 9064566711 ⟨3,4,false,p2028,b2028⟩ .empty .empty)) (.node 16268920875 ⟨3,4,false,p2127,b2127⟩ (.node 14467832334 ⟨3,4,false,p2078,b2078⟩ .empty .empty) (.node 18070009416 ⟨3,4,false,p2160,b2160⟩ .empty .empty))) (.node 30677629203 ⟨3,4,false,p2581,b2581⟩ (.node 25274363580 ⟨3,4,false,p2483,b2483⟩ (.node 23473275039 ⟨3,4,false,p2370,b2370⟩ .empty .empty) (.node 27075452121 ⟨3,4,false,p2484,b2484⟩ .empty .empty)) (.node 34279806285 ⟨3,4,false,p2727,b2727⟩ (.node 32478717744 ⟨3,4,false,p2726,b2726⟩ .empty .empty) (.node 36080894826 ⟨3,4,false,p2760,b2760⟩ .empty .empty))))
theorem b1928 : SubtreeBound4 4 4 false p1928 :=
  checkPartition4_sound d1928 _ _ _ _ (by decide +kernel)
noncomputable def p2841 : PartialMachine 4 := unpackPartial4 59512968
noncomputable def d2841 : SubtreeDB4 := (.node 59624100 ⟨3,3,false,p3474,b3474⟩ (.node 59577795 ⟨3,3,false,p3022,b3022⟩ (.node 59550012 ⟨3,3,false,p2924,b2924⟩ (.node 59540751 ⟨3,3,false,p2923,b2923⟩ (.node 59531490 ⟨3,3,false,p2842,b2842⟩ .empty .empty) .empty) (.node 59559273 ⟨3,4,false,p2925,b2925⟩ .empty .empty)) (.node 59596317 ⟨3,3,false,p3184,b3184⟩ (.node 59587056 ⟨3,3,false,p3103,b3103⟩ .empty .empty) (.node 59605578 ⟨3,4,false,p3265,b3265⟩ .empty .empty))) (.node 59670405 ⟨3,3,false,p3686,b3686⟩ (.node 59642622 ⟨3,3,false,p3556,b3556⟩ (.node 59633361 ⟨3,3,false,p3555,b3555⟩ .empty .empty) (.node 59651883 ⟨3,4,false,p3557,b3557⟩ .empty .empty)) (.node 59688927 ⟨3,3,false,p3768,b3768⟩ (.node 59679666 ⟨3,3,false,p3767,b3767⟩ .empty .empty) (.node 59698188 ⟨3,4,false,p3769,b3769⟩ .empty .empty))))
theorem b2841 : SubtreeBound4 4 3 false p2841 :=
  checkPartition4_sound d2841 _ _ _ _ (by decide +kernel)
noncomputable def p3980 : PartialMachine 4 := unpackPartial4 60096411
noncomputable def d3980 : SubtreeDB4 := (.node 1089289863 ⟨3,4,false,p4293,b4293⟩ (.node 660459258 ⟨3,4,false,p3985,b3985⟩ (.node 403160895 ⟨3,4,false,p3983,b3983⟩ (.node 317394774 ⟨3,4,false,p3982,b3982⟩ (.node 231628653 ⟨3,4,false,p3981,b3981⟩ .empty .empty) .empty) (.node 488927016 ⟨3,4,false,p3984,b3984⟩ .empty .empty)) (.node 831991500 ⟨3,4,false,p4195,b4195⟩ (.node 746225379 ⟨3,4,false,p4098,b4098⟩ .empty .empty) (.node 917757621 ⟨3,4,false,p4196,b4196⟩ .empty .empty))) (.node 1518120468 ⟨3,4,false,p4473,b4473⟩ (.node 1260822105 ⟨3,4,false,p4471,b4471⟩ (.node 1175055984 ⟨3,4,false,p4470,b4470⟩ .empty .empty) (.node 1346588226 ⟨3,4,false,p4472,b4472⟩ .empty .empty)) (.node 1689652710 ⟨3,4,false,p4827,b4827⟩ (.node 1603886589 ⟨3,4,false,p4650,b4650⟩ .empty .empty) (.node 1775418831 ⟨3,4,false,p4828,b4828⟩ .empty .empty))))
theorem b3980 : SubtreeBound4 4 4 false p3980 :=
  checkPartition4_sound d3980 _ _ _ _ (by decide +kernel)
noncomputable def p4973 : PartialMachine 4 := unpackPartial4 60485373
noncomputable def d4973 : SubtreeDB4 := (.node 60485625 ⟨3,3,false,p5446,b5446⟩ (.node 60485520 ⟨3,3,false,p5202,b5202⟩ (.node 60485457 ⟨3,3,false,p5056,b5056⟩ (.node 60485436 ⟨3,3,false,p4975,b4975⟩ (.node 60485415 ⟨3,3,false,p4974,b4974⟩ .empty .empty) .empty) (.node 60485478 ⟨3,4,false,p5057,b5057⟩ .empty .empty)) (.node 60485562 ⟨3,3,false,p5284,b5284⟩ (.node 60485541 ⟨3,3,false,p5203,b5203⟩ .empty .empty) (.node 60485583 ⟨3,4,false,p5285,b5285⟩ .empty .empty))) (.node 60485730 ⟨3,3,false,p5786,b5786⟩ (.node 60485667 ⟨3,3,false,p5608,b5608⟩ (.node 60485646 ⟨3,3,false,p5527,b5527⟩ .empty .empty) (.node 60485688 ⟨3,4,false,p5609,b5609⟩ .empty .empty)) (.node 60485772 ⟨3,3,false,p5868,b5868⟩ (.node 60485751 ⟨3,3,false,p5787,b5787⟩ .empty .empty) (.node 60485793 ⟨3,4,false,p5869,b5869⟩ .empty .empty))))
theorem b4973 : SubtreeBound4 4 3 false p4973 :=
  checkPartition4_sound d4973 _ _ _ _ (by decide +kernel)
noncomputable def p6078 : PartialMachine 4 := unpackPartial4 60679854
noncomputable def d6078 : SubtreeDB4 := (.node 60790986 ⟨3,3,false,p6359,b6359⟩ (.node 60744681 ⟨3,3,false,p6243,b6243⟩ (.node 60716898 ⟨3,3,false,p6161,b6161⟩ (.node 60707637 ⟨3,3,false,p6160,b6160⟩ (.node 60698376 ⟨3,3,false,p6079,b6079⟩ .empty .empty) .empty) (.node 60726159 ⟨3,4,false,p6162,b6162⟩ .empty .empty)) (.node 60763203 ⟨3,3,false,p6245,b6245⟩ (.node 60753942 ⟨3,3,false,p6244,b6244⟩ .empty .empty) (.node 60772464 ⟨3,4,false,p6246,b6246⟩ .empty .empty))) (.node 60837291 ⟨3,3,false,p6571,b6571⟩ (.node 60809508 ⟨3,3,false,p6441,b6441⟩ (.node 60800247 ⟨3,3,false,p6440,b6440⟩ .empty .empty) (.node 60818769 ⟨3,4,false,p6442,b6442⟩ .empty .empty)) (.node 60855813 ⟨3,3,false,p6653,b6653⟩ (.node 60846552 ⟨3,3,false,p6652,b6652⟩ .empty .empty) (.node 60865074 ⟨3,4,false,p6654,b6654⟩ .empty .empty))))
theorem b6078 : SubtreeBound4 4 3 false p6078 :=
  checkPartition4_sound d6078 _ _ _ _ (by decide +kernel)
noncomputable def p6848 : PartialMachine 4 := unpackPartial4 61068816
noncomputable def d6848 : SubtreeDB4 := (.node 21674131308 ⟨3,4,false,p7609,b7609⟩ (.node 12668688603 ⟨3,4,false,p7333,b7333⟩ (.node 7265422980 ⟨3,4,false,p7267,b7267⟩ (.node 5464334439 ⟨3,4,false,p7058,b7058⟩ (.node 3663245898 ⟨3,4,false,p6849,b6849⟩ .empty .empty) .empty) (.node 9066511521 ⟨3,4,false,p7268,b7268⟩ .empty .empty)) (.node 16270865685 ⟨3,4,false,p7495,b7495⟩ (.node 14469777144 ⟨3,4,false,p7334,b7334⟩ .empty .empty) (.node 18071954226 ⟨3,4,false,p7576,b7576⟩ .empty .empty))) (.node 30679574013 ⟨3,4,false,p8077,b8077⟩ (.node 25276308390 ⟨3,4,false,p7947,b7947⟩ (.node 23475219849 ⟨3,4,false,p7770,b7770⟩ .empty .empty) (.node 27077396931 ⟨3,4,false,p7948,b7948⟩ .empty .empty)) (.node 34281751095 ⟨3,4,false,p8399,b8399⟩ (.node 32480662554 ⟨3,4,false,p8206,b8206⟩ .empty .empty) (.node 36082839636 ⟨3,4,false,p8480,b8480⟩ .empty .empty))))
theorem b6848 : SubtreeBound4 4 4 false p6848 :=
  checkPartition4_sound d6848 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part119
