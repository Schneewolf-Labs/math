import SchneewolfMath.BusyBeaver.BB4.Part065Join000
import SchneewolfMath.BusyBeaver.BB4.Part065Join001
import SchneewolfMath.BusyBeaver.BB4.Part065Join002
import SchneewolfMath.BusyBeaver.BB4.Part065Join003
import SchneewolfMath.BusyBeaver.BB4.Part065Join004
import SchneewolfMath.BusyBeaver.BB4.Part065Tree000
import SchneewolfMath.BusyBeaver.BB4.Part065Tree002
import SchneewolfMath.BusyBeaver.BB4.Part065Tree003
import SchneewolfMath.BusyBeaver.BB4.Part065Tree004
import SchneewolfMath.BusyBeaver.BB4.Part065Tree005
import SchneewolfMath.BusyBeaver.BB4.Part065Tree007
import SchneewolfMath.BusyBeaver.BB4.Part065Tree008
import SchneewolfMath.BusyBeaver.BB4.Part065Tree009
import SchneewolfMath.BusyBeaver.BB4.Part065Tree010
import SchneewolfMath.BusyBeaver.BB4.Part065Tree011
import SchneewolfMath.BusyBeaver.BB4.Part065Tree012
import SchneewolfMath.BusyBeaver.BB4.Part065Tree014
import SchneewolfMath.BusyBeaver.BB4.Part065Tree015
import SchneewolfMath.BusyBeaver.BB4.Part065Tree016
import SchneewolfMath.BusyBeaver.BB4.Part065Tree017
import SchneewolfMath.BusyBeaver.BB4.Part065Tree018
import SchneewolfMath.BusyBeaver.BB4.Part065Tree019
import SchneewolfMath.BusyBeaver.BB4.Part065Tree022
import SchneewolfMath.BusyBeaver.BB4.Part065Tree024
import SchneewolfMath.BusyBeaver.BB4.Part065Tree025
import SchneewolfMath.BusyBeaver.BB4.Part065Tree026
import SchneewolfMath.BusyBeaver.BB4.Part065Tree028
import SchneewolfMath.BusyBeaver.BB4.Part065Tree030
import SchneewolfMath.BusyBeaver.BB4.Part065Tree031
import SchneewolfMath.BusyBeaver.BB4.Part065Tree033
import SchneewolfMath.BusyBeaver.BB4.Part065Tree034
import SchneewolfMath.BusyBeaver.BB4.Part065Tree035
import SchneewolfMath.BusyBeaver.BB4.Part065Tree037
import SchneewolfMath.BusyBeaver.BB4.Part065Tree041
import SchneewolfMath.BusyBeaver.BB4.Part065Tree045
import SchneewolfMath.BusyBeaver.BB4.Part065Tree046
import SchneewolfMath.BusyBeaver.BB4.Part065Tree049
import SchneewolfMath.BusyBeaver.BB4.Part065Tree050
import SchneewolfMath.BusyBeaver.BB4.Part065Tree052
import SchneewolfMath.BusyBeaver.BB4.Part065Tree053
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part065
noncomputable def p1 : PartialMachine 4 := unpackPartial4 3606072884
noncomputable def d1 : SubtreeDB4 := (.node 3606073136 ⟨3,4,false,p378,b378⟩ (.node 3606073031 ⟨3,4,false,p198,b198⟩ (.node 3606072968 ⟨3,4,false,p4,b4⟩ (.node 3606072947 ⟨3,4,false,p3,b3⟩ (.node 3606072926 ⟨3,4,false,p2,b2⟩ .empty .empty) .empty) (.node 3606072989 ⟨3,4,false,p133,b133⟩ .empty .empty)) (.node 3606073073 ⟨3,4,false,p200,b200⟩ (.node 3606073052 ⟨3,4,false,p199,b199⟩ .empty .empty) (.node 3606073094 ⟨3,4,false,p313,b313⟩ .empty .empty))) (.node 3606073241 ⟨3,4,false,p638,b638⟩ (.node 3606073178 ⟨3,4,false,p524,b524⟩ (.node 3606073157 ⟨3,4,false,p523,b523⟩ .empty .empty) (.node 3606073199 ⟨3,4,false,p525,b525⟩ .empty .empty)) (.node 3606073283 ⟨3,4,false,p784,b784⟩ (.node 3606073262 ⟨3,4,false,p639,b639⟩ .empty .empty) (.node 3606073304 ⟨3,4,false,p897,b897⟩ .empty .empty))))
theorem b1 : SubtreeBound4 4 4 false p1 :=
  checkPartition4_sound d1 _ _ _ _ (by decide +kernel)
noncomputable def p994 : PartialMachine 4 := unpackPartial4 5407161425
noncomputable def d994 : SubtreeDB4 := (.node 5407272557 ⟨3,4,false,p1339,b1339⟩ (.node 5407226252 ⟨3,4,false,p1175,b1175⟩ (.node 5407198469 ⟨3,4,false,p997,b997⟩ (.node 5407189208 ⟨3,4,false,p996,b996⟩ (.node 5407179947 ⟨3,4,false,p995,b995⟩ .empty .empty) .empty) (.node 5407207730 ⟨3,4,false,p1126,b1126⟩ .empty .empty)) (.node 5407244774 ⟨3,4,false,p1177,b1177⟩ (.node 5407235513 ⟨3,4,false,p1176,b1176⟩ .empty .empty) (.node 5407254035 ⟨3,4,false,p1290,b1290⟩ .empty .empty))) (.node 5407318862 ⟨3,4,false,p1439,b1439⟩ (.node 5407291079 ⟨3,4,false,p1341,b1341⟩ (.node 5407281818 ⟨3,4,false,p1340,b1340⟩ .empty .empty) (.node 5407300340 ⟨3,4,false,p1342,b1342⟩ .empty .empty)) (.node 5407337384 ⟨3,4,false,p1585,b1585⟩ (.node 5407328123 ⟨3,4,false,p1440,b1440⟩ .empty .empty) (.node 5407346645 ⟨3,4,false,p1698,b1698⟩ .empty .empty))))
theorem b994 : SubtreeBound4 4 4 false p994 :=
  checkPartition4_sound d994 _ _ _ _ (by decide +kernel)
noncomputable def p1795 : PartialMachine 4 := unpackPartial4 7208249966
noncomputable def d1795 : SubtreeDB4 := (.node 7257259178 ⟨3,4,false,p2028,b2028⟩ (.node 7236838673 ⟨3,4,false,p1912,b1912⟩ (.node 7224586370 ⟨3,4,false,p1798,b1798⟩ (.node 7220502269 ⟨3,4,false,p1797,b1797⟩ (.node 7216418168 ⟨3,4,false,p1796,b1796⟩ .empty .empty) .empty) (.node 7228670471 ⟨3,4,false,p1879,b1879⟩ .empty .empty)) (.node 7245006875 ⟨3,4,false,p1914,b1914⟩ (.node 7240922774 ⟨3,4,false,p1913,b1913⟩ .empty .empty) (.node 7249090976 ⟨3,4,false,p1995,b1995⟩ .empty .empty))) (.node 7277679683 ⟨3,4,false,p2288,b2288⟩ (.node 7265427380 ⟨3,4,false,p2190,b2190⟩ (.node 7261343279 ⟨3,4,false,p2189,b2189⟩ .empty .empty) (.node 7269511481 ⟨3,4,false,p2191,b2191⟩ .empty .empty)) (.node 7285847885 ⟨3,4,false,p2434,b2434⟩ (.node 7281763784 ⟨3,4,false,p2289,b2289⟩ .empty .empty) (.node 7289931986 ⟨3,4,false,p2515,b2515⟩ .empty .empty))))
theorem b1795 : SubtreeBound4 4 4 false p1795 :=
  checkPartition4_sound d1795 _ _ _ _ (by decide +kernel)
noncomputable def p2596 : PartialMachine 4 := unpackPartial4 9009338507
noncomputable def d2596 : SubtreeDB4 := (.node 10038531959 ⟨3,4,false,p2653,b2653⟩ (.node 9609701354 ⟨3,4,false,p2649,b2649⟩ (.node 9352402991 ⟨3,4,false,p2599,b2599⟩ (.node 9266636870 ⟨3,4,false,p2598,b2598⟩ (.node 9180870749 ⟨3,4,false,p2597,b2597⟩ .empty .empty) .empty) (.node 9438169112 ⟨3,4,false,p2648,b2648⟩ .empty .empty)) (.node 9781233596 ⟨3,4,false,p2651,b2651⟩ (.node 9695467475 ⟨3,4,false,p2650,b2650⟩ .empty .empty) (.node 9866999717 ⟨3,4,false,p2652,b2652⟩ .empty .empty))) (.node 10467362564 ⟨3,4,false,p2753,b2753⟩ (.node 10210064201 ⟨3,4,false,p2751,b2751⟩ (.node 10124298080 ⟨3,4,false,p2750,b2750⟩ .empty .empty) (.node 10295830322 ⟨3,4,false,p2752,b2752⟩ .empty .empty)) (.node 10638894806 ⟨3,4,false,p2883,b2883⟩ (.node 10553128685 ⟨3,4,false,p2754,b2754⟩ .empty .empty) (.node 10724660927 ⟨3,4,false,p2884,b2884⟩ .empty .empty))))
theorem b2596 : SubtreeBound4 4 4 false p2596 :=
  checkPartition4_sound d2596 _ _ _ _ (by decide +kernel)
noncomputable def p2887 : PartialMachine 4 := unpackPartial4 16213692671
noncomputable def d2887 : SubtreeDB4 := (.node 17242886123 ⟨3,4,false,p3136,b3136⟩ (.node 16814055518 ⟨3,4,false,p3132,b3132⟩ (.node 16556757155 ⟨3,4,false,p3082,b3082⟩ (.node 16470991034 ⟨3,4,false,p3001,b3001⟩ (.node 16385224913 ⟨3,4,false,p2888,b2888⟩ .empty .empty) .empty) (.node 16642523276 ⟨3,4,false,p3131,b3131⟩ .empty .empty)) (.node 16985587760 ⟨3,4,false,p3134,b3134⟩ (.node 16899821639 ⟨3,4,false,p3133,b3133⟩ .empty .empty) (.node 17071353881 ⟨3,4,false,p3135,b3135⟩ .empty .empty))) (.node 17671716728 ⟨3,4,false,p3716,b3716⟩ (.node 17414418365 ⟨3,4,false,p3554,b3554⟩ (.node 17328652244 ⟨3,4,false,p3345,b3345⟩ .empty .empty) (.node 17500184486 ⟨3,4,false,p3651,b3651⟩ .empty .empty)) (.node 17843248970 ⟨3,4,false,p3878,b3878⟩ (.node 17757482849 ⟨3,4,false,p3717,b3717⟩ .empty .empty) (.node 17929015091 ⟨3,4,false,p3879,b3879⟩ .empty .empty))))
theorem b2887 : SubtreeBound4 4 4 false p2887 :=
  checkPartition4_sound d2887 _ _ _ _ (by decide +kernel)
noncomputable def p3880 : PartialMachine 4 := unpackPartial4 18014781212
noncomputable def d3880 : SubtreeDB4 := (.node 19043974664 ⟨3,4,false,p4145,b4145⟩ (.node 18615144059 ⟨3,4,false,p4141,b4141⟩ (.node 18357845696 ⟨3,4,false,p4043,b4043⟩ (.node 18272079575 ⟨3,4,false,p3882,b3882⟩ (.node 18186313454 ⟨3,4,false,p3881,b3881⟩ .empty .empty) .empty) (.node 18443611817 ⟨3,4,false,p4140,b4140⟩ .empty .empty)) (.node 18786676301 ⟨3,4,false,p4143,b4143⟩ (.node 18700910180 ⟨3,4,false,p4142,b4142⟩ .empty .empty) (.node 18872442422 ⟨3,4,false,p4144,b4144⟩ .empty .empty))) (.node 19472805269 ⟨3,4,false,p4453,b4453⟩ (.node 19215506906 ⟨3,4,false,p4451,b4451⟩ (.node 19129740785 ⟨3,4,false,p4306,b4306⟩ .empty .empty) (.node 19301273027 ⟨3,4,false,p4452,b4452⟩ .empty .empty)) (.node 19644337511 ⟨3,4,false,p4615,b4615⟩ (.node 19558571390 ⟨3,4,false,p4454,b4454⟩ .empty .empty) (.node 19730103632 ⟨3,4,false,p4616,b4616⟩ .empty .empty))))
theorem b3880 : SubtreeBound4 4 4 false p3880 :=
  checkPartition4_sound d3880 _ _ _ _ (by decide +kernel)
noncomputable def p4617 : PartialMachine 4 := unpackPartial4 21616958294
noncomputable def d4617 : SubtreeDB4 := (.node 21616958546 ⟨3,4,false,p5442,b5442⟩ (.node 21616958441 ⟨3,4,false,p4990,b4990⟩ (.node 21616958378 ⟨3,4,false,p4620,b4620⟩ (.node 21616958357 ⟨3,4,false,p4619,b4619⟩ (.node 21616958336 ⟨3,4,false,p4618,b4618⟩ .empty .empty) .empty) (.node 21616958399 ⟨3,4,false,p4845,b4845⟩ .empty .empty)) (.node 21616958483 ⟨3,4,false,p5136,b5136⟩ (.node 21616958462 ⟨3,4,false,p4991,b4991⟩ .empty .empty) (.node 21616958504 ⟨3,4,false,p5297,b5297⟩ .empty .empty))) (.node 21616958651 ⟨3,4,false,p5718,b5718⟩ (.node 21616958588 ⟨3,4,false,p5572,b5572⟩ (.node 21616958567 ⟨3,4,false,p5571,b5571⟩ .empty .empty) (.node 21616958609 ⟨3,4,false,p5573,b5573⟩ .empty .empty)) (.node 21616958693 ⟨3,4,false,p5896,b5896⟩ (.node 21616958672 ⟨3,4,false,p5719,b5719⟩ .empty .empty) (.node 21616958714 ⟨3,4,false,p6089,b6089⟩ .empty .empty))))
theorem b4617 : SubtreeBound4 4 4 false p4617 :=
  checkPartition4_sound d4617 _ _ _ _ (by decide +kernel)
noncomputable def p6090 : PartialMachine 4 := unpackPartial4 23418046835
noncomputable def d6090 : SubtreeDB4 := (.node 23418157967 ⟨3,4,false,p6659,b6659⟩ (.node 23418111662 ⟨3,4,false,p6351,b6351⟩ (.node 23418083879 ⟨3,4,false,p6093,b6093⟩ (.node 23418074618 ⟨3,4,false,p6092,b6092⟩ (.node 23418065357 ⟨3,4,false,p6091,b6091⟩ .empty .empty) .empty) (.node 23418093140 ⟨3,4,false,p6302,b6302⟩ .empty .empty)) (.node 23418130184 ⟨3,4,false,p6497,b6497⟩ (.node 23418120923 ⟨3,4,false,p6496,b6496⟩ .empty .empty) (.node 23418139445 ⟨3,4,false,p6658,b6658⟩ .empty .empty))) (.node 23418204272 ⟨3,4,false,p6759,b6759⟩ (.node 23418176489 ⟨3,4,false,p6661,b6661⟩ (.node 23418167228 ⟨3,4,false,p6660,b6660⟩ .empty .empty) (.node 23418185750 ⟨3,4,false,p6662,b6662⟩ .empty .empty)) (.node 23418222794 ⟨3,4,false,p7017,b7017⟩ (.node 23418213533 ⟨3,4,false,p6888,b6888⟩ .empty .empty) (.node 23418232055 ⟨3,4,false,p7178,b7178⟩ .empty .empty))))
theorem b6090 : SubtreeBound4 4 4 false p6090 :=
  checkPartition4_sound d6090 _ _ _ _ (by decide +kernel)
noncomputable def p7179 : PartialMachine 4 := unpackPartial4 25219135376
noncomputable def d7179 : SubtreeDB4 := (.node 25268144588 ⟨3,4,false,p7748,b7748⟩ (.node 25247724083 ⟨3,4,false,p7392,b7392⟩ (.node 25235471780 ⟨3,4,false,p7182,b7182⟩ (.node 25231387679 ⟨3,4,false,p7181,b7181⟩ (.node 25227303578 ⟨3,4,false,p7180,b7180⟩ .empty .empty) .empty) (.node 25239555881 ⟨3,4,false,p7327,b7327⟩ .empty .empty)) (.node 25255892285 ⟨3,4,false,p7666,b7666⟩ (.node 25251808184 ⟨3,4,false,p7537,b7537⟩ .empty .empty) (.node 25259976386 ⟨3,4,false,p7747,b7747⟩ .empty .empty))) (.node 25288565093 ⟨3,4,false,p7992,b7992⟩ (.node 25276312790 ⟨3,4,false,p7894,b7894⟩ (.node 25272228689 ⟨3,4,false,p7893,b7893⟩ .empty .empty) (.node 25280396891 ⟨3,4,false,p7895,b7895⟩ .empty .empty)) (.node 25296733295 ⟨3,4,false,p8234,b8234⟩ (.node 25292649194 ⟨3,4,false,p8121,b8121⟩ .empty .empty) (.node 25300817396 ⟨3,4,false,p8315,b8315⟩ .empty .empty))))
theorem b7179 : SubtreeBound4 4 4 false p7179 :=
  checkPartition4_sound d7179 _ _ _ _ (by decide +kernel)
noncomputable def p8316 : PartialMachine 4 := unpackPartial4 27020223917
noncomputable def d8316 : SubtreeDB4 := (.node 28049417369 ⟨3,4,false,p8709,b8709⟩ (.node 27620586764 ⟨3,4,false,p8401,b8401⟩ (.node 27363288401 ⟨3,4,false,p8319,b8319⟩ (.node 27277522280 ⟨3,4,false,p8318,b8318⟩ (.node 27191756159 ⟨3,4,false,p8317,b8317⟩ .empty .empty) .empty) (.node 27449054522 ⟨3,4,false,p8400,b8400⟩ .empty .empty)) (.node 27792119006 ⟨3,4,false,p8611,b8611⟩ (.node 27706352885 ⟨3,4,false,p8514,b8514⟩ .empty .empty) (.node 27877885127 ⟨3,4,false,p8708,b8708⟩ .empty .empty))) (.node 28478247974 ⟨3,4,false,p8825,b8825⟩ (.node 28220949611 ⟨3,4,false,p8823,b8823⟩ (.node 28135183490 ⟨3,4,false,p8822,b8822⟩ .empty .empty) (.node 28306715732 ⟨3,4,false,p8824,b8824⟩ .empty .empty)) (.node 28649780216 ⟨3,4,false,p9163,b9163⟩ (.node 28564014095 ⟨3,4,false,p8986,b8986⟩ .empty .empty) (.node 28735546337 ⟨3,4,false,p9308,b9308⟩ .empty .empty))))
theorem b8316 : SubtreeBound4 4 4 false p8316 :=
  checkPartition4_sound d8316 _ _ _ _ (by decide +kernel)
noncomputable def p9310 : PartialMachine 4 := unpackPartial4 32423489540
noncomputable def d9310 : SubtreeDB4 := (.node 32472498752 ⟨3,4,false,p10295,b10295⟩ (.node 32452078247 ⟨3,4,false,p9907,b9907⟩ (.node 32439825944 ⟨3,4,false,p9601,b9601⟩ (.node 32435741843 ⟨3,4,false,p9504,b9504⟩ (.node 32431657742 ⟨3,4,false,p9311,b9311⟩ .empty .empty) .empty) (.node 32443910045 ⟨3,4,false,p9746,b9746⟩ .empty .empty)) (.node 32460246449 ⟨3,4,false,p10197,b10197⟩ (.node 32456162348 ⟨3,4,false,p10068,b10068⟩ .empty .empty) (.node 32464330550 ⟨3,4,false,p10294,b10294⟩ .empty .empty))) (.node 32492919257 ⟨3,4,false,p10923,b10923⟩ (.node 32480666954 ⟨3,4,false,p10649,b10649⟩ (.node 32476582853 ⟨3,4,false,p10504,b10504⟩ .empty .empty) (.node 32484751055 ⟨3,4,false,p10746,b10746⟩ .empty .empty)) (.node 32501087459 ⟨3,4,false,p11181,b11181⟩ (.node 32497003358 ⟨3,4,false,p11068,b11068⟩ .empty .empty) (.node 32505171560 ⟨3,4,false,p11278,b11278⟩ .empty .empty))))
theorem b9310 : SubtreeBound4 4 4 false p9310 :=
  checkPartition4_sound d9310 _ _ _ _ (by decide +kernel)
noncomputable def p11279 : PartialMachine 4 := unpackPartial4 34224578081
noncomputable def d11279 : SubtreeDB4 := (.node 35253771533 ⟨3,4,false,p11656,b11656⟩ (.node 34824940928 ⟨3,4,false,p11652,b11652⟩ (.node 34567642565 ⟨3,4,false,p11554,b11554⟩ (.node 34481876444 ⟨3,4,false,p11409,b11409⟩ (.node 34396110323 ⟨3,4,false,p11280,b11280⟩ .empty .empty) .empty) (.node 34653408686 ⟨3,4,false,p11651,b11651⟩ .empty .empty)) (.node 34996473170 ⟨3,4,false,p11654,b11654⟩ (.node 34910707049 ⟨3,4,false,p11653,b11653⟩ .empty .empty) (.node 35082239291 ⟨3,4,false,p11655,b11655⟩ .empty .empty))) (.node 35682602138 ⟨3,4,false,p12268,b12268⟩ (.node 35425303775 ⟨3,4,false,p12026,b12026⟩ (.node 35339537654 ⟨3,4,false,p11833,b11833⟩ .empty .empty) (.node 35511069896 ⟨3,4,false,p12171,b12171⟩ .empty .empty)) (.node 35854134380 ⟨3,4,false,p12414,b12414⟩ (.node 35768368259 ⟨3,4,false,p12269,b12269⟩ .empty .empty) (.node 35939900501 ⟨3,4,false,p12415,b12415⟩ .empty .empty))))
theorem b11279 : SubtreeBound4 4 4 false p11279 :=
  checkPartition4_sound d11279 _ _ _ _ (by decide +kernel)
noncomputable def p12416 : PartialMachine 4 := unpackPartial4 36025666622
noncomputable def d12416 : SubtreeDB4 := (.node 37054860074 ⟨3,4,false,p12745,b12745⟩ (.node 36626029469 ⟨3,4,false,p12741,b12741⟩ (.node 36368731106 ⟨3,4,false,p12643,b12643⟩ (.node 36282964985 ⟨3,4,false,p12530,b12530⟩ (.node 36197198864 ⟨3,4,false,p12417,b12417⟩ .empty .empty) .empty) (.node 36454497227 ⟨3,4,false,p12740,b12740⟩ .empty .empty)) (.node 36797561711 ⟨3,4,false,p12743,b12743⟩ (.node 36711795590 ⟨3,4,false,p12742,b12742⟩ .empty .empty) (.node 36883327832 ⟨3,4,false,p12744,b12744⟩ .empty .empty))) (.node 37483690679 ⟨3,4,false,p13229,b13229⟩ (.node 37226392316 ⟨3,4,false,p13083,b13083⟩ (.node 37140626195 ⟨3,4,false,p12922,b12922⟩ .empty .empty) (.node 37312158437 ⟨3,4,false,p13228,b13228⟩ .empty .empty)) (.node 37655222921 ⟨3,4,false,p13391,b13391⟩ (.node 37569456800 ⟨3,4,false,p13230,b13230⟩ .empty .empty) (.node 37740989042 ⟨3,4,false,p13392,b13392⟩ .empty .empty))))
theorem b12416 : SubtreeBound4 4 4 false p12416 :=
  checkPartition4_sound d12416 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part065
