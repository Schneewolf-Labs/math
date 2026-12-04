import SchneewolfMath.BusyBeaver.BB4.Part188Join000
import SchneewolfMath.BusyBeaver.BB4.Part188Join001
import SchneewolfMath.BusyBeaver.BB4.Part188Join002
import SchneewolfMath.BusyBeaver.BB4.Part188Join003
import SchneewolfMath.BusyBeaver.BB4.Part188Join004
import SchneewolfMath.BusyBeaver.BB4.Part188Tree000
import SchneewolfMath.BusyBeaver.BB4.Part188Tree003
import SchneewolfMath.BusyBeaver.BB4.Part188Tree006
import SchneewolfMath.BusyBeaver.BB4.Part188Tree007
import SchneewolfMath.BusyBeaver.BB4.Part188Tree009
import SchneewolfMath.BusyBeaver.BB4.Part188Tree010
import SchneewolfMath.BusyBeaver.BB4.Part188Tree011
import SchneewolfMath.BusyBeaver.BB4.Part188Tree012
import SchneewolfMath.BusyBeaver.BB4.Part188Tree014
import SchneewolfMath.BusyBeaver.BB4.Part188Tree015
import SchneewolfMath.BusyBeaver.BB4.Part188Tree018
import SchneewolfMath.BusyBeaver.BB4.Part188Tree023
import SchneewolfMath.BusyBeaver.BB4.Part188Tree024
import SchneewolfMath.BusyBeaver.BB4.Part188Tree032
import SchneewolfMath.BusyBeaver.BB4.Part188Tree033
import SchneewolfMath.BusyBeaver.BB4.Part188Tree040
import SchneewolfMath.BusyBeaver.BB4.Part188Tree041
import SchneewolfMath.BusyBeaver.BB4.Part188Tree043
import SchneewolfMath.BusyBeaver.BB4.Part188Tree044
import SchneewolfMath.BusyBeaver.BB4.Part188Tree046
import SchneewolfMath.BusyBeaver.BB4.Part188Tree047
import SchneewolfMath.BusyBeaver.BB4.Part188Tree049
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part188
noncomputable def p1 : PartialMachine 4 := unpackPartial4 3603157884
noncomputable def d1 : SubtreeDB4 := (.node 3603158136 ⟨3,4,false,p218,b218⟩ (.node 3603158031 ⟨3,4,false,p118,b118⟩ (.node 3603157968 ⟨3,4,false,p4,b4⟩ (.node 3603157947 ⟨3,4,false,p3,b3⟩ (.node 3603157926 ⟨3,4,false,p2,b2⟩ .empty .empty) .empty) (.node 3603157989 ⟨3,4,false,p69,b69⟩ .empty .empty)) (.node 3603158073 ⟨3,4,false,p120,b120⟩ (.node 3603158052 ⟨3,4,false,p119,b119⟩ .empty .empty) (.node 3603158094 ⟨3,4,false,p169,b169⟩ .empty .empty))) (.node 3603158241 ⟨3,4,false,p798,b798⟩ (.node 3603158178 ⟨3,4,false,p524,b524⟩ (.node 3603158157 ⟨3,4,false,p347,b347⟩ .empty .empty) (.node 3603158199 ⟨3,4,false,p653,b653⟩ .empty .empty)) (.node 3603158283 ⟨3,4,false,p800,b800⟩ (.node 3603158262 ⟨3,4,false,p799,b799⟩ .empty .empty) (.node 3603158304 ⟨3,4,false,p801,b801⟩ .empty .empty))))
theorem b1 : SubtreeBound4 4 4 false p1 :=
  checkPartition4_sound d1 _ _ _ _ (by decide +kernel)
noncomputable def p898 : PartialMachine 4 := unpackPartial4 5404246425
noncomputable def d898 : SubtreeDB4 := (.node 5404357557 ⟨3,4,false,p1083,b1083⟩ (.node 5404311252 ⟨3,4,false,p999,b999⟩ (.node 5404283469 ⟨3,4,false,p901,b901⟩ (.node 5404274208 ⟨3,4,false,p900,b900⟩ (.node 5404264947 ⟨3,4,false,p899,b899⟩ .empty .empty) .empty) (.node 5404292730 ⟨3,4,false,p966,b966⟩ .empty .empty)) (.node 5404329774 ⟨3,4,false,p1001,b1001⟩ (.node 5404320513 ⟨3,4,false,p1000,b1000⟩ .empty .empty) (.node 5404339035 ⟨3,4,false,p1050,b1050⟩ .empty .empty))) (.node 5404403862 ⟨3,4,false,p1615,b1615⟩ (.node 5404376079 ⟨3,4,false,p1373,b1373⟩ (.node 5404366818 ⟨3,4,false,p1228,b1228⟩ .empty .empty) (.node 5404385340 ⟨3,4,false,p1502,b1502⟩ .empty .empty)) (.node 5404422384 ⟨3,4,false,p1617,b1617⟩ (.node 5404413123 ⟨3,4,false,p1616,b1616⟩ .empty .empty) (.node 5404431645 ⟨3,4,false,p1618,b1618⟩ .empty .empty))))
theorem b898 : SubtreeBound4 4 4 false p898 :=
  checkPartition4_sound d898 _ _ _ _ (by decide +kernel)
noncomputable def p1699 : PartialMachine 4 := unpackPartial4 7205334966
noncomputable def d1699 : SubtreeDB4 := (.node 7254344178 ⟨3,4,false,p1948,b1948⟩ (.node 7233923673 ⟨3,4,false,p1832,b1832⟩ (.node 7221671370 ⟨3,4,false,p1766,b1766⟩ (.node 7217587269 ⟨3,4,false,p1701,b1701⟩ (.node 7213503168 ⟨3,4,false,p1700,b1700⟩ .empty .empty) .empty) (.node 7225755471 ⟨3,4,false,p1799,b1799⟩ .empty .empty)) (.node 7242091875 ⟨3,4,false,p1866,b1866⟩ (.node 7238007774 ⟨3,4,false,p1833,b1833⟩ .empty .empty) (.node 7246175976 ⟨3,4,false,p1915,b1915⟩ .empty .empty))) (.node 7274764683 ⟨3,4,false,p2512,b2512⟩ (.node 7262512380 ⟨3,4,false,p2350,b2350⟩ (.node 7258428279 ⟨3,4,false,p2157,b2157⟩ .empty .empty) (.node 7266596481 ⟨3,4,false,p2415,b2415⟩ .empty .empty)) (.node 7282932885 ⟨3,4,false,p2514,b2514⟩ (.node 7278848784 ⟨3,4,false,p2513,b2513⟩ .empty .empty) (.node 7287016986 ⟨3,4,false,p2547,b2547⟩ .empty .empty))))
theorem b1699 : SubtreeBound4 4 4 false p1699 :=
  checkPartition4_sound d1699 _ _ _ _ (by decide +kernel)
noncomputable def p2628 : PartialMachine 4 := unpackPartial4 9006423507
noncomputable def d2628 : SubtreeDB4 := (.node 10035616959 ⟨3,4,false,p2637,b2637⟩ (.node 9606786354 ⟨3,4,false,p2633,b2633⟩ (.node 9349487991 ⟨3,4,false,p2631,b2631⟩ (.node 9263721870 ⟨3,4,false,p2630,b2630⟩ (.node 9177955749 ⟨3,4,false,p2629,b2629⟩ .empty .empty) .empty) (.node 9435254112 ⟨3,4,false,p2632,b2632⟩ .empty .empty)) (.node 9778318596 ⟨3,4,false,p2635,b2635⟩ (.node 9692552475 ⟨3,4,false,p2634,b2634⟩ .empty .empty) (.node 9864084717 ⟨3,4,false,p2636,b2636⟩ .empty .empty))) (.node 10464447564 ⟨3,4,false,p2945,b2945⟩ (.node 10207149201 ⟨3,4,false,p2943,b2943⟩ (.node 10121383080 ⟨3,4,false,p2798,b2798⟩ .empty .empty) (.node 10292915322 ⟨3,4,false,p2944,b2944⟩ .empty .empty)) (.node 10635979806 ⟨3,4,false,p2947,b2947⟩ (.node 10550213685 ⟨3,4,false,p2946,b2946⟩ .empty .empty) (.node 10721745927 ⟨3,4,false,p2948,b2948⟩ .empty .empty))))
theorem b2628 : SubtreeBound4 4 4 false p2628 :=
  checkPartition4_sound d2628 _ _ _ _ (by decide +kernel)
noncomputable def p2951 : PartialMachine 4 := unpackPartial4 16210777671
noncomputable def d2951 : SubtreeDB4 := (.node 17239971123 ⟨3,4,false,p3120,b3120⟩ (.node 16811140518 ⟨3,4,false,p3116,b3116⟩ (.node 16553842155 ⟨3,4,false,p3066,b3066⟩ (.node 16468076034 ⟨3,4,false,p3017,b3017⟩ (.node 16382309913 ⟨3,4,false,p2952,b2952⟩ .empty .empty) .empty) (.node 16639608276 ⟨3,4,false,p3115,b3115⟩ .empty .empty)) (.node 16982672760 ⟨3,4,false,p3118,b3118⟩ (.node 16896906639 ⟨3,4,false,p3117,b3117⟩ .empty .empty) (.node 17068438881 ⟨3,4,false,p3119,b3119⟩ .empty .empty))) (.node 17668801728 ⟨3,4,false,p3764,b3764⟩ (.node 17411503365 ⟨3,4,false,p3586,b3586⟩ (.node 17325737244 ⟨3,4,false,p3345,b3345⟩ .empty .empty) (.node 17497269486 ⟨3,4,false,p3715,b3715⟩ .empty .empty)) (.node 17840333970 ⟨3,4,false,p3766,b3766⟩ (.node 17754567849 ⟨3,4,false,p3765,b3765⟩ .empty .empty) (.node 17926100091 ⟨3,4,false,p3767,b3767⟩ .empty .empty))))
theorem b2951 : SubtreeBound4 4 4 false p2951 :=
  checkPartition4_sound d2951 _ _ _ _ (by decide +kernel)
noncomputable def p3768 : PartialMachine 4 := unpackPartial4 18011866212
noncomputable def d3768 : SubtreeDB4 := (.node 19041059664 ⟨3,4,false,p3777,b3777⟩ (.node 18612229059 ⟨3,4,false,p3773,b3773⟩ (.node 18354930696 ⟨3,4,false,p3771,b3771⟩ (.node 18269164575 ⟨3,4,false,p3770,b3770⟩ (.node 18183398454 ⟨3,4,false,p3769,b3769⟩ .empty .empty) .empty) (.node 18440696817 ⟨3,4,false,p3772,b3772⟩ .empty .empty)) (.node 18783761301 ⟨3,4,false,p3775,b3775⟩ (.node 18697995180 ⟨3,4,false,p3774,b3774⟩ .empty .empty) (.node 18869527422 ⟨3,4,false,p3776,b3776⟩ .empty .empty))) (.node 19469890269 ⟨3,4,false,p4021,b4021⟩ (.node 19212591906 ⟨3,4,false,p4019,b4019⟩ (.node 19126825785 ⟨3,4,false,p3906,b3906⟩ .empty .empty) (.node 19298358027 ⟨3,4,false,p4020,b4020⟩ .empty .empty)) (.node 19641422511 ⟨3,4,false,p4023,b4023⟩ (.node 19555656390 ⟨3,4,false,p4022,b4022⟩ .empty .empty) (.node 19727188632 ⟨3,4,false,p4024,b4024⟩ .empty .empty))))
theorem b3768 : SubtreeBound4 4 4 false p3768 :=
  checkPartition4_sound d3768 _ _ _ _ (by decide +kernel)
noncomputable def p4025 : PartialMachine 4 := unpackPartial4 21614043294
noncomputable def d4025 : SubtreeDB4 := (.node 21614043546 ⟨3,4,false,p5138,b5138⟩ (.node 21614043441 ⟨3,4,false,p4654,b4654⟩ (.node 21614043378 ⟨3,4,false,p4316,b4316⟩ (.node 21614043357 ⟨3,4,false,p4171,b4171⟩ (.node 21614043336 ⟨3,4,false,p4026,b4026⟩ .empty .empty) .empty) (.node 21614043399 ⟨3,4,false,p4477,b4477⟩ .empty .empty)) (.node 21614043483 ⟨3,4,false,p4800,b4800⟩ (.node 21614043462 ⟨3,4,false,p4655,b4655⟩ .empty .empty) (.node 21614043504 ⟨3,4,false,p5009,b5009⟩ .empty .empty))) (.node 21614043651 ⟨3,4,false,p5830,b5830⟩ (.node 21614043588 ⟨3,4,false,p5476,b5476⟩ (.node 21614043567 ⟨3,4,false,p5251,b5251⟩ .empty .empty) (.node 21614043609 ⟨3,4,false,p5653,b5653⟩ .empty .empty)) (.node 21614043693 ⟨3,4,false,p5944,b5944⟩ (.node 21614043672 ⟨3,4,false,p5831,b5831⟩ .empty .empty) (.node 21614043714 ⟨3,4,false,p6137,b6137⟩ .empty .empty))))
theorem b4025 : SubtreeBound4 4 4 false p4025 :=
  checkPartition4_sound d4025 _ _ _ _ (by decide +kernel)
noncomputable def p6138 : PartialMachine 4 := unpackPartial4 23415131835
noncomputable def d6138 : SubtreeDB4 := (.node 23415242967 ⟨3,4,false,p7427,b7427⟩ (.node 23415196662 ⟨3,4,false,p6799,b6799⟩ (.node 23415168879 ⟨3,4,false,p6477,b6477⟩ (.node 23415159618 ⟨3,4,false,p6348,b6348⟩ (.node 23415150357 ⟨3,4,false,p6139,b6139⟩ .empty .empty) .empty) (.node 23415178140 ⟨3,4,false,p6638,b6638⟩ .empty .empty)) (.node 23415215184 ⟨3,4,false,p7121,b7121⟩ (.node 23415205923 ⟨3,4,false,p6992,b6992⟩ .empty .empty) (.node 23415224445 ⟨3,4,false,p7282,b7282⟩ .empty .empty))) (.node 23415289272 ⟨3,4,false,p8103,b8103⟩ (.node 23415261489 ⟨3,4,false,p7749,b7749⟩ (.node 23415252228 ⟨3,4,false,p7604,b7604⟩ .empty .empty) (.node 23415270750 ⟨3,4,false,p7926,b7926⟩ .empty .empty)) (.node 23415307794 ⟨3,4,false,p8249,b8249⟩ (.node 23415298533 ⟨3,4,false,p8248,b8248⟩ .empty .empty) (.node 23415317055 ⟨3,4,false,p8378,b8378⟩ .empty .empty))))
theorem b6138 : SubtreeBound4 4 4 false p6138 :=
  checkPartition4_sound d6138 _ _ _ _ (by decide +kernel)
noncomputable def p8379 : PartialMachine 4 := unpackPartial4 25216220376
noncomputable def d8379 : SubtreeDB4 := (.node 25265229588 ⟨3,4,false,p9300,b9300⟩ (.node 25244809083 ⟨3,4,false,p8784,b8784⟩ (.node 25232556780 ⟨3,4,false,p8686,b8686⟩ (.node 25228472679 ⟨3,4,false,p8557,b8557⟩ (.node 25224388578 ⟨3,4,false,p8380,b8380⟩ .empty .empty) .empty) (.node 25236640881 ⟨3,4,false,p8719,b8719⟩ .empty .empty)) (.node 25252977285 ⟨3,4,false,p9186,b9186⟩ (.node 25248893184 ⟨3,4,false,p8977,b8977⟩ .empty .empty) (.node 25257061386 ⟨3,4,false,p9235,b9235⟩ .empty .empty))) (.node 25285650093 ⟨3,4,false,p9896,b9896⟩ (.node 25273397790 ⟨3,4,false,p9734,b9734⟩ (.node 25269313689 ⟨3,4,false,p9541,b9541⟩ .empty .empty) (.node 25277481891 ⟨3,4,false,p9799,b9799⟩ .empty .empty)) (.node 25293818295 ⟨3,4,false,p10218,b10218⟩ (.node 25289734194 ⟨3,4,false,p10057,b10057⟩ .empty .empty) (.node 25297902396 ⟨3,4,false,p10219,b10219⟩ .empty .empty))))
theorem b8379 : SubtreeBound4 4 4 false p8379 :=
  checkPartition4_sound d8379 _ _ _ _ (by decide +kernel)
noncomputable def p10220 : PartialMachine 4 := unpackPartial4 27017308917
noncomputable def d10220 : SubtreeDB4 := (.node 28046502369 ⟨3,4,false,p10853,b10853⟩ (.node 27617671764 ⟨3,4,false,p10385,b10385⟩ (.node 27360373401 ⟨3,4,false,p10383,b10383⟩ (.node 27274607280 ⟨3,4,false,p10382,b10382⟩ (.node 27188841159 ⟨3,4,false,p10221,b10221⟩ .empty .empty) .empty) (.node 27446139522 ⟨3,4,false,p10384,b10384⟩ .empty .empty)) (.node 27789204006 ⟨3,4,false,p10723,b10723⟩ (.node 27703437885 ⟨3,4,false,p10562,b10562⟩ .empty .empty) (.node 27874970127 ⟨3,4,false,p10852,b10852⟩ .empty .empty))) (.node 28475332974 ⟨3,4,false,p11209,b11209⟩ (.node 28218034611 ⟨3,4,false,p11207,b11207⟩ (.node 28132268490 ⟨3,4,false,p11030,b11030⟩ .empty .empty) (.node 28303800732 ⟨3,4,false,p11208,b11208⟩ .empty .empty)) (.node 28646865216 ⟨3,4,false,p11531,b11531⟩ (.node 28561099095 ⟨3,4,false,p11370,b11370⟩ .empty .empty) (.node 28732631337 ⟨3,4,false,p11676,b11676⟩ .empty .empty))))
theorem b10220 : SubtreeBound4 4 4 false p10220 :=
  checkPartition4_sound d10220 _ _ _ _ (by decide +kernel)
noncomputable def p11680 : PartialMachine 4 := unpackPartial4 36022751622
noncomputable def d11680 : SubtreeDB4 := (.node 37051945074 ⟨3,4,false,p11961,b11961⟩ (.node 36623114469 ⟨3,4,false,p11957,b11957⟩ (.node 36365816106 ⟨3,4,false,p11875,b11875⟩ (.node 36280049985 ⟨3,4,false,p11778,b11778⟩ (.node 36194283864 ⟨3,4,false,p11681,b11681⟩ .empty .empty) .empty) (.node 36451582227 ⟨3,4,false,p11956,b11956⟩ .empty .empty)) (.node 36794646711 ⟨3,4,false,p11959,b11959⟩ (.node 36708880590 ⟨3,4,false,p11958,b11958⟩ .empty .empty) (.node 36880412832 ⟨3,4,false,p11960,b11960⟩ .empty .empty))) (.node 37480775679 ⟨3,4,false,p12461,b12461⟩ (.node 37223477316 ⟨3,4,false,p12315,b12315⟩ (.node 37137711195 ⟨3,4,false,p12138,b12138⟩ .empty .empty) (.node 37309243437 ⟨3,4,false,p12460,b12460⟩ .empty .empty)) (.node 37652307921 ⟨3,4,false,p12463,b12463⟩ (.node 37566541800 ⟨3,4,false,p12462,b12462⟩ .empty .empty) (.node 37738074042 ⟨3,4,false,p12464,b12464⟩ .empty .empty))))
theorem b11680 : SubtreeBound4 4 4 false p11680 :=
  checkPartition4_sound d11680 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part188
