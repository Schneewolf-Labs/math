import SchneewolfMath.BusyBeaver.BB4.Part058Join000
import SchneewolfMath.BusyBeaver.BB4.Part058Join001
import SchneewolfMath.BusyBeaver.BB4.Part058Join002
import SchneewolfMath.BusyBeaver.BB4.Part058Join003
import SchneewolfMath.BusyBeaver.BB4.Part058Tree000
import SchneewolfMath.BusyBeaver.BB4.Part058Tree002
import SchneewolfMath.BusyBeaver.BB4.Part058Tree003
import SchneewolfMath.BusyBeaver.BB4.Part058Tree004
import SchneewolfMath.BusyBeaver.BB4.Part058Tree005
import SchneewolfMath.BusyBeaver.BB4.Part058Tree006
import SchneewolfMath.BusyBeaver.BB4.Part058Tree007
import SchneewolfMath.BusyBeaver.BB4.Part058Tree008
import SchneewolfMath.BusyBeaver.BB4.Part058Tree011
import SchneewolfMath.BusyBeaver.BB4.Part058Tree012
import SchneewolfMath.BusyBeaver.BB4.Part058Tree015
import SchneewolfMath.BusyBeaver.BB4.Part058Tree016
import SchneewolfMath.BusyBeaver.BB4.Part058Tree017
import SchneewolfMath.BusyBeaver.BB4.Part058Tree018
import SchneewolfMath.BusyBeaver.BB4.Part058Tree019
import SchneewolfMath.BusyBeaver.BB4.Part058Tree021
import SchneewolfMath.BusyBeaver.BB4.Part058Tree022
import SchneewolfMath.BusyBeaver.BB4.Part058Tree023
import SchneewolfMath.BusyBeaver.BB4.Part058Tree025
import SchneewolfMath.BusyBeaver.BB4.Part058Tree027
import SchneewolfMath.BusyBeaver.BB4.Part058Tree032
import SchneewolfMath.BusyBeaver.BB4.Part058Tree034
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part058
noncomputable def p4 : PartialMachine 4 := unpackPartial4 2386259
noncomputable def d4 : SubtreeDB4 := (.node 1031579711 ⟨3,4,false,p77,b77⟩ (.node 602749106 ⟨3,4,false,p9,b9⟩ (.node 345450743 ⟨3,4,false,p7,b7⟩ (.node 259684622 ⟨3,4,false,p6,b6⟩ (.node 173918501 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 431216864 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 774281348 ⟨3,4,false,p11,b11⟩ (.node 688515227 ⟨3,4,false,p10,b10⟩ .empty .empty) (.node 860047469 ⟨3,4,false,p12,b12⟩ .empty .empty))) (.node 1460410316 ⟨3,4,false,p81,b81⟩ (.node 1203111953 ⟨3,4,false,p79,b79⟩ (.node 1117345832 ⟨3,4,false,p78,b78⟩ .empty .empty) (.node 1288878074 ⟨3,4,false,p80,b80⟩ .empty .empty)) (.node 1631942558 ⟨3,4,false,p387,b387⟩ (.node 1546176437 ⟨3,4,false,p258,b258⟩ .empty .empty) (.node 1717708679 ⟨3,4,false,p500,b500⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p645 : PartialMachine 4 := unpackPartial4 2404781
noncomputable def d645 : SubtreeDB4 := (.node 2405033 ⟨3,3,false,p766,b766⟩ (.node 2404928 ⟨3,3,false,p682,b682⟩ (.node 2404865 ⟨3,3,false,p648,b648⟩ (.node 2404844 ⟨3,3,false,p647,b647⟩ (.node 2404823 ⟨3,3,false,p646,b646⟩ .empty .empty) .empty) (.node 2404886 ⟨3,4,false,p649,b649⟩ .empty .empty)) (.node 2404970 ⟨3,3,false,p684,b684⟩ (.node 2404949 ⟨3,3,false,p683,b683⟩ .empty .empty) (.node 2404991 ⟨3,4,false,p685,b685⟩ .empty .empty))) (.node 2405138 ⟨3,3,false,p866,b866⟩ (.node 2405075 ⟨3,3,false,p768,b768⟩ (.node 2405054 ⟨3,3,false,p767,b767⟩ .empty .empty) (.node 2405096 ⟨3,4,false,p769,b769⟩ .empty .empty)) (.node 2405180 ⟨3,3,false,p948,b948⟩ (.node 2405159 ⟨3,3,false,p867,b867⟩ .empty .empty) (.node 2405201 ⟨3,4,false,p1029,b1029⟩ .empty .empty))))
theorem b645 : SubtreeBound4 4 3 false p645 :=
  checkPartition4_sound d645 _ _ _ _ (by decide +kernel)
noncomputable def p1191 : PartialMachine 4 := unpackPartial4 2423303
noncomputable def d1191 : SubtreeDB4 := (.node 51432515 ⟨3,3,false,p1328,b1328⟩ (.node 31012010 ⟨3,3,false,p1244,b1244⟩ (.node 18759707 ⟨3,3,false,p1194,b1194⟩ (.node 14675606 ⟨3,3,false,p1193,b1193⟩ (.node 10591505 ⟨3,3,false,p1192,b1192⟩ .empty .empty) .empty) (.node 22843808 ⟨3,4,false,p1195,b1195⟩ .empty .empty)) (.node 39180212 ⟨3,3,false,p1246,b1246⟩ (.node 35096111 ⟨3,3,false,p1245,b1245⟩ .empty .empty) (.node 43264313 ⟨3,4,false,p1247,b1247⟩ .empty .empty))) (.node 71853020 ⟨3,3,false,p1428,b1428⟩ (.node 59600717 ⟨3,3,false,p1330,b1330⟩ (.node 55516616 ⟨3,3,false,p1329,b1329⟩ .empty .empty) (.node 63684818 ⟨3,4,false,p1331,b1331⟩ .empty .empty)) (.node 80021222 ⟨3,3,false,p1510,b1510⟩ (.node 75937121 ⟨3,3,false,p1509,b1509⟩ .empty .empty) (.node 84105323 ⟨3,4,false,p1591,b1591⟩ .empty .empty))))
theorem b1191 : SubtreeBound4 4 3 false p1191 :=
  checkPartition4_sound d1191 _ _ _ _ (by decide +kernel)
noncomputable def p1752 : PartialMachine 4 := unpackPartial4 2432564
noncomputable def d1752 : SubtreeDB4 := (.node 21615495056 ⟨3,4,false,p2033,b2033⟩ (.node 12610052351 ⟨3,4,false,p1885,b1885⟩ (.node 7206786728 ⟨3,4,false,p1755,b1755⟩ (.node 5405698187 ⟨3,4,false,p1754,b1754⟩ (.node 3604609646 ⟨3,4,false,p1753,b1753⟩ .empty .empty) .empty) (.node 9007875269 ⟨3,4,false,p1820,b1820⟩ .empty .empty)) (.node 16212229433 ⟨3,4,false,p1887,b1887⟩ (.node 14411140892 ⟨3,4,false,p1886,b1886⟩ .empty .empty) (.node 18013317974 ⟨3,4,false,p1968,b1968⟩ .empty .empty))) (.node 30620937761 ⟨3,4,false,p2197,b2197⟩ (.node 25217672138 ⟨3,4,false,p2099,b2099⟩ (.node 23416583597 ⟨3,4,false,p2098,b2098⟩ .empty .empty) (.node 27018760679 ⟨3,4,false,p2100,b2100⟩ .empty .empty)) (.node 34223114843 ⟨3,4,false,p2551,b2551⟩ (.node 32422026302 ⟨3,4,false,p2358,b2358⟩ .empty .empty) (.node 36024203384 ⟨3,4,false,p2728,b2728⟩ .empty .empty))))
theorem b1752 : SubtreeBound4 4 4 false p1752 :=
  checkPartition4_sound d1752 _ _ _ _ (by decide +kernel)
noncomputable def p2876 : PartialMachine 4 := unpackPartial4 2478869
noncomputable def d2876 : SubtreeDB4 := (.node 1031672321 ⟨3,4,false,p3173,b3173⟩ (.node 602841716 ⟨3,4,false,p2881,b2881⟩ (.node 345543353 ⟨3,4,false,p2879,b2879⟩ (.node 259777232 ⟨3,4,false,p2878,b2878⟩ (.node 174011111 ⟨3,4,false,p2877,b2877⟩ .empty .empty) .empty) (.node 431309474 ⟨3,4,false,p2880,b2880⟩ .empty .empty)) (.node 774373958 ⟨3,4,false,p2979,b2979⟩ (.node 688607837 ⟨3,4,false,p2978,b2978⟩ .empty .empty) (.node 860140079 ⟨3,4,false,p3092,b3092⟩ .empty .empty))) (.node 1460502926 ⟨3,4,false,p3177,b3177⟩ (.node 1203204563 ⟨3,4,false,p3175,b3175⟩ (.node 1117438442 ⟨3,4,false,p3174,b3174⟩ .empty .empty) (.node 1288970684 ⟨3,4,false,p3176,b3176⟩ .empty .empty)) (.node 1632035168 ⟨3,4,false,p3467,b3467⟩ (.node 1546269047 ⟨3,4,false,p3338,b3338⟩ .empty .empty) (.node 1717801289 ⟨3,4,false,p3660,b3660⟩ .empty .empty))))
theorem b2876 : SubtreeBound4 4 4 false p2876 :=
  checkPartition4_sound d2876 _ _ _ _ (by decide +kernel)
noncomputable def p3821 : PartialMachine 4 := unpackPartial4 2497391
noncomputable def d3821 : SubtreeDB4 := (.node 2497643 ⟨3,3,false,p4374,b4374⟩ (.node 2497538 ⟨3,3,false,p4082,b4082⟩ (.node 2497475 ⟨3,3,false,p3824,b3824⟩ (.node 2497454 ⟨3,3,false,p3823,b3823⟩ (.node 2497433 ⟨3,3,false,p3822,b3822⟩ .empty .empty) .empty) (.node 2497496 ⟨3,4,false,p3905,b3905⟩ .empty .empty)) (.node 2497580 ⟨3,3,false,p4084,b4084⟩ (.node 2497559 ⟨3,3,false,p4083,b4083⟩ .empty .empty) (.node 2497601 ⟨3,4,false,p4165,b4165⟩ .empty .empty))) (.node 2497748 ⟨3,3,false,p4618,b4618⟩ (.node 2497685 ⟨3,3,false,p4376,b4376⟩ (.node 2497664 ⟨3,3,false,p4375,b4375⟩ .empty .empty) (.node 2497706 ⟨3,4,false,p4457,b4457⟩ .empty .empty)) (.node 2497790 ⟨3,3,false,p4700,b4700⟩ (.node 2497769 ⟨3,3,false,p4619,b4619⟩ .empty .empty) (.node 2497811 ⟨3,4,false,p4781,b4781⟩ .empty .empty))))
theorem b3821 : SubtreeBound4 4 3 false p3821 :=
  checkPartition4_sound d3821 _ _ _ _ (by decide +kernel)
noncomputable def p4974 : PartialMachine 4 := unpackPartial4 2506652
noncomputable def d4974 : SubtreeDB4 := (.node 51515864 ⟨3,3,false,p5495,b5495⟩ (.node 31095359 ⟨3,3,false,p5251,b5251⟩ (.node 18843056 ⟨3,3,false,p5057,b5057⟩ (.node 14758955 ⟨3,3,false,p5056,b5056⟩ (.node 10674854 ⟨3,3,false,p4975,b4975⟩ .empty .empty) .empty) (.node 22927157 ⟨3,4,false,p5058,b5058⟩ .empty .empty)) (.node 39263561 ⟨3,3,false,p5333,b5333⟩ (.node 35179460 ⟨3,3,false,p5332,b5332⟩ .empty .empty) (.node 43347662 ⟨3,4,false,p5334,b5334⟩ .empty .empty))) (.node 71936369 ⟨3,3,false,p5755,b5755⟩ (.node 59684066 ⟨3,3,false,p5577,b5577⟩ (.node 55599965 ⟨3,3,false,p5576,b5576⟩ .empty .empty) (.node 63768167 ⟨3,4,false,p5578,b5578⟩ .empty .empty)) (.node 80104571 ⟨3,3,false,p5837,b5837⟩ (.node 76020470 ⟨3,3,false,p5836,b5836⟩ .empty .empty) (.node 84188672 ⟨3,4,false,p5918,b5918⟩ .empty .empty))))
theorem b4974 : SubtreeBound4 4 3 false p4974 :=
  checkPartition4_sound d4974 _ _ _ _ (by decide +kernel)
noncomputable def p6095 : PartialMachine 4 := unpackPartial4 2515913
noncomputable def d6095 : SubtreeDB4 := (.node 51525125 ⟨3,3,false,p6888,b6888⟩ (.node 31104620 ⟨3,3,false,p6516,b6516⟩ (.node 18852317 ⟨3,3,false,p6258,b6258⟩ (.node 14768216 ⟨3,3,false,p6177,b6177⟩ (.node 10684115 ⟨3,3,false,p6096,b6096⟩ .empty .empty) .empty) (.node 22936418 ⟨3,4,false,p6339,b6339⟩ .empty .empty)) (.node 39272822 ⟨3,3,false,p6598,b6598⟩ (.node 35188721 ⟨3,3,false,p6517,b6517⟩ .empty .empty) (.node 43356923 ⟨3,4,false,p6679,b6679⟩ .empty .empty))) (.node 71945630 ⟨3,3,false,p7148,b7148⟩ (.node 59693327 ⟨3,3,false,p6970,b6970⟩ (.node 55609226 ⟨3,3,false,p6969,b6969⟩ .empty .empty) (.node 63777428 ⟨3,4,false,p6971,b6971⟩ .empty .empty)) (.node 80113832 ⟨3,3,false,p7310,b7310⟩ (.node 76029731 ⟨3,3,false,p7229,b7229⟩ .empty .empty) (.node 84197933 ⟨3,4,false,p7391,b7391⟩ .empty .empty))))
theorem b6095 : SubtreeBound4 4 3 false p6095 :=
  checkPartition4_sound d6095 _ _ _ _ (by decide +kernel)
noncomputable def p7584 : PartialMachine 4 := unpackPartial4 2525174
noncomputable def d7584 : SubtreeDB4 := (.node 21615587666 ⟨3,4,false,p8649,b8649⟩ (.node 12610144961 ⟨3,4,false,p8165,b8165⟩ (.node 7206879338 ⟨3,4,false,p7891,b7891⟩ (.node 5405790797 ⟨3,4,false,p7746,b7746⟩ (.node 3604702256 ⟨3,4,false,p7585,b7585⟩ .empty .empty) .empty) (.node 9007967879 ⟨3,4,false,p8068,b8068⟩ .empty .empty)) (.node 16212322043 ⟨3,4,false,p8327,b8327⟩ (.node 14411233502 ⟨3,4,false,p8166,b8166⟩ .empty .empty) (.node 18013410584 ⟨3,4,false,p8488,b8488⟩ .empty .empty))) (.node 30621030371 ⟨3,4,false,p9053,b9053⟩ (.node 25217764748 ⟨3,4,false,p8795,b8795⟩ (.node 23416676207 ⟨3,4,false,p8794,b8794⟩ .empty .empty) (.node 27018853289 ⟨3,4,false,p8956,b8956⟩ .empty .empty)) (.node 34223207453 ⟨3,4,false,p9391,b9391⟩ (.node 32422118912 ⟨3,4,false,p9182,b9182⟩ .empty .empty) (.node 36024295994 ⟨3,4,false,p9584,b9584⟩ .empty .empty))))
theorem b7584 : SubtreeBound4 4 4 false p7584 :=
  checkPartition4_sound d7584 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part058
