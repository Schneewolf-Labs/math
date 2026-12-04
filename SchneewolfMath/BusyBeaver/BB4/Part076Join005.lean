import SchneewolfMath.BusyBeaver.BB4.Part076Join000
import SchneewolfMath.BusyBeaver.BB4.Part076Join001
import SchneewolfMath.BusyBeaver.BB4.Part076Join002
import SchneewolfMath.BusyBeaver.BB4.Part076Join003
import SchneewolfMath.BusyBeaver.BB4.Part076Join004
import SchneewolfMath.BusyBeaver.BB4.Part076Tree000
import SchneewolfMath.BusyBeaver.BB4.Part076Tree001
import SchneewolfMath.BusyBeaver.BB4.Part076Tree002
import SchneewolfMath.BusyBeaver.BB4.Part076Tree003
import SchneewolfMath.BusyBeaver.BB4.Part076Tree004
import SchneewolfMath.BusyBeaver.BB4.Part076Tree005
import SchneewolfMath.BusyBeaver.BB4.Part076Tree006
import SchneewolfMath.BusyBeaver.BB4.Part076Tree007
import SchneewolfMath.BusyBeaver.BB4.Part076Tree008
import SchneewolfMath.BusyBeaver.BB4.Part076Tree012
import SchneewolfMath.BusyBeaver.BB4.Part076Tree013
import SchneewolfMath.BusyBeaver.BB4.Part076Tree014
import SchneewolfMath.BusyBeaver.BB4.Part076Tree015
import SchneewolfMath.BusyBeaver.BB4.Part076Tree016
import SchneewolfMath.BusyBeaver.BB4.Part076Tree018
import SchneewolfMath.BusyBeaver.BB4.Part076Tree019
import SchneewolfMath.BusyBeaver.BB4.Part076Tree022
import SchneewolfMath.BusyBeaver.BB4.Part076Tree023
import SchneewolfMath.BusyBeaver.BB4.Part076Tree024
import SchneewolfMath.BusyBeaver.BB4.Part076Tree025
import SchneewolfMath.BusyBeaver.BB4.Part076Tree026
import SchneewolfMath.BusyBeaver.BB4.Part076Tree028
import SchneewolfMath.BusyBeaver.BB4.Part076Tree029
import SchneewolfMath.BusyBeaver.BB4.Part076Tree033
import SchneewolfMath.BusyBeaver.BB4.Part076Tree034
import SchneewolfMath.BusyBeaver.BB4.Part076Tree035
import SchneewolfMath.BusyBeaver.BB4.Part076Tree038
import SchneewolfMath.BusyBeaver.BB4.Part076Tree039
import SchneewolfMath.BusyBeaver.BB4.Part076Tree043
import SchneewolfMath.BusyBeaver.BB4.Part076Tree046
import SchneewolfMath.BusyBeaver.BB4.Part076Tree047
import SchneewolfMath.BusyBeaver.BB4.Part076Tree049
import SchneewolfMath.BusyBeaver.BB4.Part076Tree050
import SchneewolfMath.BusyBeaver.BB4.Part076Tree051
import SchneewolfMath.BusyBeaver.BB4.Part076Tree052
import SchneewolfMath.BusyBeaver.BB4.Part076Tree055
import SchneewolfMath.BusyBeaver.BB4.Part076Tree058
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part076
noncomputable def p1 : PartialMachine 4 := unpackPartial4 2342201
noncomputable def d1 : SubtreeDB4 := (.node 51351413 ⟨3,3,false,p522,b522⟩ (.node 30930908 ⟨3,3,false,p310,b310⟩ (.node 18678605 ⟨3,3,false,p84,b84⟩ (.node 14594504 ⟨3,3,false,p3,b3⟩ (.node 10510403 ⟨3,3,false,p2,b2⟩ .empty .empty) .empty) (.node 22762706 ⟨3,4,false,p165,b165⟩ .empty .empty)) (.node 39099110 ⟨3,3,false,p312,b312⟩ (.node 35015009 ⟨3,3,false,p311,b311⟩ .empty .empty) (.node 43183211 ⟨3,4,false,p393,b393⟩ .empty .empty))) (.node 71771918 ⟨3,3,false,p862,b862⟩ (.node 59519615 ⟨3,3,false,p604,b604⟩ (.node 55435514 ⟨3,3,false,p523,b523⟩ .empty .empty) (.node 63603716 ⟨3,4,false,p685,b685⟩ .empty .empty)) (.node 79940120 ⟨3,3,false,p864,b864⟩ (.node 75856019 ⟨3,3,false,p863,b863⟩ .empty .empty) (.node 84024221 ⟨3,4,false,p865,b865⟩ .empty .empty))))
theorem b1 : SubtreeBound4 4 3 false p1 :=
  checkPartition4_sound d1 _ _ _ _ (by decide +kernel)
noncomputable def p995 : PartialMachine 4 := unpackPartial4 2342243
noncomputable def d995 : SubtreeDB4 := (.node 2453375 ⟨3,3,false,p1452,b1452⟩ (.node 2407070 ⟨3,3,false,p1112,b1112⟩ (.node 2379287 ⟨3,3,false,p998,b998⟩ (.node 2370026 ⟨3,3,false,p997,b997⟩ (.node 2360765 ⟨3,3,false,p996,b996⟩ .empty .empty) .empty) (.node 2388548 ⟨3,4,false,p999,b999⟩ .empty .empty)) (.node 2425592 ⟨3,3,false,p1194,b1194⟩ (.node 2416331 ⟨3,3,false,p1113,b1113⟩ .empty .empty) (.node 2434853 ⟨3,4,false,p1275,b1275⟩ .empty .empty))) (.node 2499680 ⟨3,3,false,p1680,b1680⟩ (.node 2471897 ⟨3,3,false,p1534,b1534⟩ (.node 2462636 ⟨3,3,false,p1453,b1453⟩ .empty .empty) (.node 2481158 ⟨3,4,false,p1535,b1535⟩ .empty .empty)) (.node 2518202 ⟨3,3,false,p1762,b1762⟩ (.node 2508941 ⟨3,3,false,p1681,b1681⟩ .empty .empty) (.node 2527463 ⟨3,4,false,p1763,b1763⟩ .empty .empty))))
theorem b995 : SubtreeBound4 4 3 false p995 :=
  checkPartition4_sound d995 _ _ _ _ (by decide +kernel)
noncomputable def p1956 : PartialMachine 4 := unpackPartial4 2342264
noncomputable def d1956 : SubtreeDB4 := (.node 1031535716 ⟨3,4,false,p2557,b2557⟩ (.node 602705111 ⟨3,4,false,p2073,b2073⟩ (.node 345406748 ⟨3,4,false,p1959,b1959⟩ (.node 259640627 ⟨3,4,false,p1958,b1958⟩ (.node 173874506 ⟨3,4,false,p1957,b1957⟩ .empty .empty) .empty) (.node 431172869 ⟨3,4,false,p2072,b2072⟩ .empty .empty)) (.node 774237353 ⟨3,4,false,p2283,b2283⟩ (.node 688471232 ⟨3,4,false,p2122,b2122⟩ .empty .empty) (.node 860003474 ⟨3,4,false,p2444,b2444⟩ .empty .empty))) (.node 1460366321 ⟨3,4,false,p3057,b3057⟩ (.node 1203067958 ⟨3,4,false,p2895,b2895⟩ (.node 1117301837 ⟨3,4,false,p2654,b2654⟩ .empty .empty) (.node 1288834079 ⟨3,4,false,p3056,b3056⟩ .empty .empty)) (.node 1631898563 ⟨3,4,false,p3363,b3363⟩ (.node 1546132442 ⟨3,4,false,p3138,b3138⟩ .empty .empty) (.node 1717664684 ⟨3,4,false,p3364,b3364⟩ .empty .empty))))
theorem b1956 : SubtreeBound4 4 4 false p1956 :=
  checkPartition4_sound d1956 _ _ _ _ (by decide +kernel)
noncomputable def p3510 : PartialMachine 4 := unpackPartial4 2342327
noncomputable def d3510 : SubtreeDB4 := (.node 2453459 ⟨3,3,false,p3599,b3599⟩ (.node 2407154 ⟨3,3,false,p3547,b3547⟩ (.node 2379371 ⟨3,3,false,p3513,b3513⟩ (.node 2370110 ⟨3,3,false,p3512,b3512⟩ (.node 2360849 ⟨3,3,false,p3511,b3511⟩ .empty .empty) .empty) (.node 2388632 ⟨3,4,false,p3514,b3514⟩ .empty .empty)) (.node 2425676 ⟨3,3,false,p3549,b3549⟩ (.node 2416415 ⟨3,3,false,p3548,b3548⟩ .empty .empty) (.node 2434937 ⟨3,4,false,p3550,b3550⟩ .empty .empty))) (.node 2499764 ⟨3,3,false,p3811,b3811⟩ (.node 2471981 ⟨3,3,false,p3681,b3681⟩ (.node 2462720 ⟨3,3,false,p3600,b3600⟩ .empty .empty) (.node 2481242 ⟨3,4,false,p3682,b3682⟩ .empty .empty)) (.node 2518286 ⟨3,3,false,p3813,b3813⟩ (.node 2509025 ⟨3,3,false,p3812,b3812⟩ .empty .empty) (.node 2527547 ⟨3,4,false,p3814,b3814⟩ .empty .empty))))
theorem b3510 : SubtreeBound4 4 3 false p3510 :=
  checkPartition4_sound d3510 _ _ _ _ (by decide +kernel)
noncomputable def p3911 : PartialMachine 4 := unpackPartial4 2342348
noncomputable def d3911 : SubtreeDB4 := (.node 51351560 ⟨3,3,false,p4256,b4256⟩ (.node 30931055 ⟨3,3,false,p4092,b4092⟩ (.node 18678752 ⟨3,3,false,p3914,b3914⟩ (.node 14594651 ⟨3,3,false,p3913,b3913⟩ (.node 10510550 ⟨3,3,false,p3912,b3912⟩ .empty .empty) .empty) (.node 22762853 ⟨3,4,false,p3995,b3995⟩ .empty .empty)) (.node 39099257 ⟨3,3,false,p4094,b4094⟩ (.node 35015156 ⟨3,3,false,p4093,b4093⟩ .empty .empty) (.node 43183358 ⟨3,4,false,p4175,b4175⟩ .empty .empty))) (.node 71772065 ⟨3,3,false,p4708,b4708⟩ (.node 59519762 ⟨3,3,false,p4418,b4418⟩ (.node 55435661 ⟨3,3,false,p4337,b4337⟩ .empty .empty) (.node 63603863 ⟨3,4,false,p4499,b4499⟩ .empty .empty)) (.node 79940267 ⟨3,3,false,p4710,b4710⟩ (.node 75856166 ⟨3,3,false,p4709,b4709⟩ .empty .empty) (.node 84024368 ⟨3,4,false,p4711,b4711⟩ .empty .empty))))
theorem b3911 : SubtreeBound4 4 3 false p3911 :=
  checkPartition4_sound d3911 _ _ _ _ (by decide +kernel)
noncomputable def p4840 : PartialMachine 4 := unpackPartial4 2342369
noncomputable def d4840 : SubtreeDB4 := (.node 21615404861 ⟨3,4,false,p5233,b5233⟩ (.node 12609962156 ⟨3,4,false,p5037,b5037⟩ (.node 7206696533 ⟨3,4,false,p4843,b4843⟩ (.node 5405607992 ⟨3,4,false,p4842,b4842⟩ (.node 3604519451 ⟨3,4,false,p4841,b4841⟩ .empty .empty) .empty) (.node 9007785074 ⟨3,4,false,p4940,b4940⟩ .empty .empty)) (.node 16212139238 ⟨3,4,false,p5039,b5039⟩ (.node 14411050697 ⟨3,4,false,p5038,b5038⟩ .empty .empty) (.node 18013227779 ⟨3,4,false,p5136,b5136⟩ .empty .empty))) (.node 30620847566 ⟨3,4,false,p5797,b5797⟩ (.node 25217581943 ⟨3,4,false,p5475,b5475⟩ (.node 23416493402 ⟨3,4,false,p5330,b5330⟩ .empty .empty) (.node 27018670484 ⟨3,4,false,p5636,b5636⟩ .empty .empty)) (.node 34223024648 ⟨3,4,false,p5799,b5799⟩ (.node 32421936107 ⟨3,4,false,p5798,b5798⟩ .empty .empty) (.node 36024113189 ⟨3,4,false,p5800,b5800⟩ .empty .empty))))
theorem b4840 : SubtreeBound4 4 4 false p4840 :=
  checkPartition4_sound d4840 _ _ _ _ (by decide +kernel)
noncomputable def p5897 : PartialMachine 4 := unpackPartial4 2342411
noncomputable def d5897 : SubtreeDB4 := (.node 2453543 ⟨3,3,false,p6322,b6322⟩ (.node 2407238 ⟨3,3,false,p6078,b6078⟩ (.node 2379455 ⟨3,3,false,p5980,b5980⟩ (.node 2370194 ⟨3,3,false,p5979,b5979⟩ (.node 2360933 ⟨3,3,false,p5898,b5898⟩ .empty .empty) .empty) (.node 2388716 ⟨3,4,false,p5981,b5981⟩ .empty .empty)) (.node 2425760 ⟨3,3,false,p6080,b6080⟩ (.node 2416499 ⟨3,3,false,p6079,b6079⟩ .empty .empty) (.node 2435021 ⟨3,4,false,p6161,b6161⟩ .empty .empty))) (.node 2499848 ⟨3,3,false,p6534,b6534⟩ (.node 2472065 ⟨3,3,false,p6404,b6404⟩ (.node 2462804 ⟨3,3,false,p6323,b6323⟩ .empty .empty) (.node 2481326 ⟨3,4,false,p6405,b6405⟩ .empty .empty)) (.node 2518370 ⟨3,3,false,p6536,b6536⟩ (.node 2509109 ⟨3,3,false,p6535,b6535⟩ .empty .empty) (.node 2527631 ⟨3,4,false,p6617,b6617⟩ .empty .empty))))
theorem b5897 : SubtreeBound4 4 3 false p5897 :=
  checkPartition4_sound d5897 _ _ _ _ (by decide +kernel)
noncomputable def p6794 : PartialMachine 4 := unpackPartial4 2342432
noncomputable def d6794 : SubtreeDB4 := (.node 51351644 ⟨3,3,false,p7475,b7475⟩ (.node 30931139 ⟨3,3,false,p7151,b7151⟩ (.node 18678836 ⟨3,3,false,p6877,b6877⟩ (.node 14594735 ⟨3,3,false,p6796,b6796⟩ (.node 10510634 ⟨3,3,false,p6795,b6795⟩ .empty .empty) .empty) (.node 22762937 ⟨3,4,false,p6958,b6958⟩ .empty .empty)) (.node 39099341 ⟨3,3,false,p7233,b7233⟩ (.node 35015240 ⟨3,3,false,p7152,b7152⟩ .empty .empty) (.node 43183442 ⟨3,4,false,p7314,b7314⟩ .empty .empty))) (.node 71772149 ⟨3,3,false,p7831,b7831⟩ (.node 59519846 ⟨3,3,false,p7557,b7557⟩ (.node 55435745 ⟨3,3,false,p7476,b7476⟩ .empty .empty) (.node 63603947 ⟨3,4,false,p7638,b7638⟩ .empty .empty)) (.node 79940351 ⟨3,3,false,p7993,b7993⟩ (.node 75856250 ⟨3,3,false,p7912,b7912⟩ .empty .empty) (.node 84024452 ⟨3,4,false,p8074,b8074⟩ .empty .empty))))
theorem b6794 : SubtreeBound4 4 3 false p6794 :=
  checkPartition4_sound d6794 _ _ _ _ (by decide +kernel)
noncomputable def p8283 : PartialMachine 4 := unpackPartial4 2342453
noncomputable def d8283 : SubtreeDB4 := (.node 2453585 ⟨3,3,false,p8788,b8788⟩ (.node 2407280 ⟨3,3,false,p8480,b8480⟩ (.node 2379497 ⟨3,3,false,p8366,b8366⟩ (.node 2370236 ⟨3,3,false,p8365,b8365⟩ (.node 2360975 ⟨3,3,false,p8284,b8284⟩ .empty .empty) .empty) (.node 2388758 ⟨3,4,false,p8367,b8367⟩ .empty .empty)) (.node 2425802 ⟨3,3,false,p8482,b8482⟩ (.node 2416541 ⟨3,3,false,p8481,b8481⟩ .empty .empty) (.node 2435063 ⟨3,4,false,p8563,b8563⟩ .empty .empty))) (.node 2499890 ⟨3,3,false,p9016,b9016⟩ (.node 2472107 ⟨3,3,false,p8870,b8870⟩ (.node 2462846 ⟨3,3,false,p8789,b8789⟩ .empty .empty) (.node 2481368 ⟨3,4,false,p8871,b8871⟩ .empty .empty)) (.node 2518412 ⟨3,3,false,p9178,b9178⟩ (.node 2509151 ⟨3,3,false,p9097,b9097⟩ .empty .empty) (.node 2527673 ⟨3,4,false,p9259,b9259⟩ .empty .empty))))
theorem b8283 : SubtreeBound4 4 3 false p8283 :=
  checkPartition4_sound d8283 _ _ _ _ (by decide +kernel)
noncomputable def p9468 : PartialMachine 4 := unpackPartial4 2342474
noncomputable def d9468 : SubtreeDB4 := (.node 1031535926 ⟨3,4,false,p10357,b10357⟩ (.node 602705321 ⟨3,4,false,p9825,b9825⟩ (.node 345406958 ⟨3,4,false,p9711,b9711⟩ (.node 259640837 ⟨3,4,false,p9710,b9710⟩ (.node 173874716 ⟨3,4,false,p9469,b9469⟩ .empty .empty) .empty) (.node 431173079 ⟨3,4,false,p9824,b9824⟩ .empty .empty)) (.node 774237563 ⟨3,4,false,p9987,b9987⟩ (.node 688471442 ⟨3,4,false,p9826,b9826⟩ .empty .empty) (.node 860003684 ⟨3,4,false,p10196,b10196⟩ .empty .empty))) (.node 1460366531 ⟨3,4,false,p10889,b10889⟩ (.node 1203068168 ⟨3,4,false,p10743,b10743⟩ (.node 1117302047 ⟨3,4,false,p10502,b10502⟩ .empty .empty) (.node 1288834289 ⟨3,4,false,p10888,b10888⟩ .empty .empty)) (.node 1631898773 ⟨3,4,false,p11259,b11259⟩ (.node 1546132652 ⟨3,4,false,p11066,b11066⟩ .empty .empty) (.node 1717664894 ⟨3,4,false,p11484,b11484⟩ .empty .empty))))
theorem b9468 : SubtreeBound4 4 4 false p9468 :=
  checkPartition4_sound d9468 _ _ _ _ (by decide +kernel)
noncomputable def p11630 : PartialMachine 4 := unpackPartial4 2342537
noncomputable def d11630 : SubtreeDB4 := (.node 2453669 ⟨3,3,false,p11959,b11959⟩ (.node 2407364 ⟨3,3,false,p11875,b11875⟩ (.node 2379581 ⟨3,3,false,p11633,b11633⟩ (.node 2370320 ⟨3,3,false,p11632,b11632⟩ (.node 2361059 ⟨3,3,false,p11631,b11631⟩ .empty .empty) .empty) (.node 2388842 ⟨3,4,false,p11714,b11714⟩ .empty .empty)) (.node 2425886 ⟨3,3,false,p11877,b11877⟩ (.node 2416625 ⟨3,3,false,p11876,b11876⟩ .empty .empty) (.node 2435147 ⟨3,4,false,p11878,b11878⟩ .empty .empty))) (.node 2499974 ⟨3,3,false,p12331,b12331⟩ (.node 2472191 ⟨3,3,false,p12041,b12041⟩ (.node 2462930 ⟨3,3,false,p11960,b11960⟩ .empty .empty) (.node 2481452 ⟨3,4,false,p12122,b12122⟩ .empty .empty)) (.node 2518496 ⟨3,3,false,p12333,b12333⟩ (.node 2509235 ⟨3,3,false,p12332,b12332⟩ .empty .empty) (.node 2527757 ⟨3,4,false,p12334,b12334⟩ .empty .empty))))
theorem b11630 : SubtreeBound4 4 3 false p11630 :=
  checkPartition4_sound d11630 _ _ _ _ (by decide +kernel)
noncomputable def p12431 : PartialMachine 4 := unpackPartial4 2342558
noncomputable def d12431 : SubtreeDB4 := (.node 51351770 ⟨3,3,false,p12920,b12920⟩ (.node 30931265 ⟨3,3,false,p12740,b12740⟩ (.node 18678962 ⟨3,3,false,p12514,b12514⟩ (.node 14594861 ⟨3,3,false,p12433,b12433⟩ (.node 10510760 ⟨3,3,false,p12432,b12432⟩ .empty .empty) .empty) (.node 22763063 ⟨3,4,false,p12595,b12595⟩ .empty .empty)) (.node 39099467 ⟨3,3,false,p12742,b12742⟩ (.node 35015366 ⟨3,3,false,p12741,b12741⟩ .empty .empty) (.node 43183568 ⟨3,4,false,p12823,b12823⟩ .empty .empty))) (.node 71772275 ⟨3,3,false,p13260,b13260⟩ (.node 59519972 ⟨3,3,false,p13002,b13002⟩ (.node 55435871 ⟨3,3,false,p12921,b12921⟩ .empty .empty) (.node 63604073 ⟨3,4,false,p13083,b13083⟩ .empty .empty)) (.node 79940477 ⟨3,3,false,p13262,b13262⟩ (.node 75856376 ⟨3,3,false,p13261,b13261⟩ .empty .empty) (.node 84024578 ⟨3,4,false,p13263,b13263⟩ .empty .empty))))
theorem b12431 : SubtreeBound4 4 3 false p12431 :=
  checkPartition4_sound d12431 _ _ _ _ (by decide +kernel)
noncomputable def p13376 : PartialMachine 4 := unpackPartial4 2342579
noncomputable def d13376 : SubtreeDB4 := (.node 21615405071 ⟨3,4,false,p14041,b14041⟩ (.node 12609962366 ⟨3,4,false,p13845,b13845⟩ (.node 7206696743 ⟨3,4,false,p13587,b13587⟩ (.node 5405608202 ⟨3,4,false,p13490,b13490⟩ (.node 3604519661 ⟨3,4,false,p13377,b13377⟩ .empty .empty) .empty) (.node 9007785284 ⟨3,4,false,p13748,b13748⟩ .empty .empty)) (.node 16212139448 ⟨3,4,false,p13847,b13847⟩ (.node 14411050907 ⟨3,4,false,p13846,b13846⟩ .empty .empty) (.node 18013227989 ⟨3,4,false,p13960,b13960⟩ .empty .empty))) (.node 30620847776 ⟨3,4,false,p14589,b14589⟩ (.node 25217582153 ⟨3,4,false,p14203,b14203⟩ (.node 23416493612 ⟨3,4,false,p14042,b14042⟩ .empty .empty) (.node 27018670694 ⟨3,4,false,p14428,b14428⟩ .empty .empty)) (.node 34223024858 ⟨3,4,false,p14591,b14591⟩ (.node 32421936317 ⟨3,4,false,p14590,b14590⟩ .empty .empty) (.node 36024113399 ⟨3,4,false,p14592,b14592⟩ .empty .empty))))
theorem b13376 : SubtreeBound4 4 4 false p13376 :=
  checkPartition4_sound d13376 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part076
