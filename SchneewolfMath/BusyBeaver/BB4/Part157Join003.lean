import SchneewolfMath.BusyBeaver.BB4.Part157Join000
import SchneewolfMath.BusyBeaver.BB4.Part157Join001
import SchneewolfMath.BusyBeaver.BB4.Part157Join002
import SchneewolfMath.BusyBeaver.BB4.Part157Tree000
import SchneewolfMath.BusyBeaver.BB4.Part157Tree001
import SchneewolfMath.BusyBeaver.BB4.Part157Tree002
import SchneewolfMath.BusyBeaver.BB4.Part157Tree003
import SchneewolfMath.BusyBeaver.BB4.Part157Tree004
import SchneewolfMath.BusyBeaver.BB4.Part157Tree005
import SchneewolfMath.BusyBeaver.BB4.Part157Tree007
import SchneewolfMath.BusyBeaver.BB4.Part157Tree008
import SchneewolfMath.BusyBeaver.BB4.Part157Tree009
import SchneewolfMath.BusyBeaver.BB4.Part157Tree010
import SchneewolfMath.BusyBeaver.BB4.Part157Tree011
import SchneewolfMath.BusyBeaver.BB4.Part157Tree013
import SchneewolfMath.BusyBeaver.BB4.Part157Tree014
import SchneewolfMath.BusyBeaver.BB4.Part157Tree015
import SchneewolfMath.BusyBeaver.BB4.Part157Tree016
import SchneewolfMath.BusyBeaver.BB4.Part157Tree017
import SchneewolfMath.BusyBeaver.BB4.Part157Tree018
import SchneewolfMath.BusyBeaver.BB4.Part157Tree019
import SchneewolfMath.BusyBeaver.BB4.Part157Tree020
import SchneewolfMath.BusyBeaver.BB4.Part157Tree023
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part157
noncomputable def p4 : PartialMachine 4 := unpackPartial4 1015200
noncomputable def d4 : SubtreeDB4 := (.node 1030208652 ⟨3,4,false,p61,b61⟩ (.node 601378047 ⟨3,4,false,p9,b9⟩ (.node 344079684 ⟨3,4,false,p7,b7⟩ (.node 258313563 ⟨3,4,false,p6,b6⟩ (.node 172547442 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 429845805 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 772910289 ⟨3,4,false,p11,b11⟩ (.node 687144168 ⟨3,4,false,p10,b10⟩ .empty .empty) (.node 858676410 ⟨3,4,false,p12,b12⟩ .empty .empty))) (.node 1459039257 ⟨3,4,false,p113,b113⟩ (.node 1201740894 ⟨3,4,false,p111,b111⟩ (.node 1115974773 ⟨3,4,false,p110,b110⟩ .empty .empty) (.node 1287507015 ⟨3,4,false,p112,b112⟩ .empty .empty)) (.node 1630571499 ⟨3,4,false,p195,b195⟩ (.node 1544805378 ⟨3,4,false,p194,b194⟩ .empty .empty) (.node 1716337620 ⟨3,4,false,p292,b292⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p469 : PartialMachine 4 := unpackPartial4 1404162
noncomputable def d469 : SubtreeDB4 := (.node 50413374 ⟨3,3,false,p558,b558⟩ (.node 29992869 ⟨3,3,false,p506,b506⟩ (.node 17740566 ⟨3,3,false,p472,b472⟩ (.node 13656465 ⟨3,3,false,p471,b471⟩ (.node 9572364 ⟨3,3,false,p470,b470⟩ .empty .empty) .empty) (.node 21824667 ⟨3,4,false,p473,b473⟩ .empty .empty)) (.node 38161071 ⟨3,3,false,p508,b508⟩ (.node 34076970 ⟨3,3,false,p507,b507⟩ .empty .empty) (.node 42245172 ⟨3,4,false,p509,b509⟩ .empty .empty))) (.node 70833879 ⟨3,3,false,p754,b754⟩ (.node 58581576 ⟨3,3,false,p560,b560⟩ (.node 54497475 ⟨3,3,false,p559,b559⟩ .empty .empty) (.node 62665677 ⟨3,4,false,p641,b641⟩ .empty .empty)) (.node 79002081 ⟨3,3,false,p756,b756⟩ (.node 74917980 ⟨3,3,false,p755,b755⟩ .empty .empty) (.node 83086182 ⟨3,4,false,p757,b757⟩ .empty .empty))))
theorem b469 : SubtreeBound4 4 3 false p469 :=
  checkPartition4_sound d469 _ _ _ _ (by decide +kernel)
noncomputable def p871 : PartialMachine 4 := unpackPartial4 1793124
noncomputable def d871 : SubtreeDB4 := (.node 50802336 ⟨3,3,false,p928,b928⟩ (.node 30381831 ⟨3,3,false,p892,b892⟩ (.node 18129528 ⟨3,3,false,p874,b874⟩ (.node 14045427 ⟨3,3,false,p873,b873⟩ (.node 9961326 ⟨3,3,false,p872,b872⟩ .empty .empty) .empty) (.node 22213629 ⟨3,4,false,p875,b875⟩ .empty .empty)) (.node 38550033 ⟨3,3,false,p894,b894⟩ (.node 34465932 ⟨3,3,false,p893,b893⟩ .empty .empty) (.node 42634134 ⟨3,4,false,p895,b895⟩ .empty .empty))) (.node 71222841 ⟨3,3,false,p1028,b1028⟩ (.node 58970538 ⟨3,3,false,p930,b930⟩ (.node 54886437 ⟨3,3,false,p929,b929⟩ .empty .empty) (.node 63054639 ⟨3,4,false,p931,b931⟩ .empty .empty)) (.node 79391043 ⟨3,3,false,p1030,b1030⟩ (.node 75306942 ⟨3,3,false,p1029,b1029⟩ .empty .empty) (.node 83475144 ⟨3,4,false,p1031,b1031⟩ .empty .empty))))
theorem b871 : SubtreeBound4 4 3 false p871 :=
  checkPartition4_sound d871 _ _ _ _ (by decide +kernel)
noncomputable def p1160 : PartialMachine 4 := unpackPartial4 1987605
noncomputable def d1160 : SubtreeDB4 := (.node 1031181057 ⟨3,4,false,p1313,b1313⟩ (.node 602350452 ⟨3,4,false,p1165,b1165⟩ (.node 345052089 ⟨3,4,false,p1163,b1163⟩ (.node 259285968 ⟨3,4,false,p1162,b1162⟩ (.node 173519847 ⟨3,4,false,p1161,b1161⟩ .empty .empty) .empty) (.node 430818210 ⟨3,4,false,p1164,b1164⟩ .empty .empty)) (.node 773882694 ⟨3,4,false,p1231,b1231⟩ (.node 688116573 ⟨3,4,false,p1230,b1230⟩ .empty .empty) (.node 859648815 ⟨3,4,false,p1264,b1264⟩ .empty .empty))) (.node 1460011662 ⟨3,4,false,p1525,b1525⟩ (.node 1202713299 ⟨3,4,false,p1395,b1395⟩ (.node 1116947178 ⟨3,4,false,p1394,b1394⟩ .empty .empty) (.node 1288479420 ⟨3,4,false,p1524,b1524⟩ .empty .empty)) (.node 1631543904 ⟨3,4,false,p1783,b1783⟩ (.node 1545777783 ⟨3,4,false,p1750,b1750⟩ .empty .empty) (.node 1717310025 ⟨3,4,false,p1880,b1880⟩ .empty .empty))))
theorem b1160 : SubtreeBound4 4 4 false p1160 :=
  checkPartition4_sound d1160 _ _ _ _ (by decide +kernel)
noncomputable def p1993 : PartialMachine 4 := unpackPartial4 2376567
noncomputable def d1993 : SubtreeDB4 := (.node 51385779 ⟨3,3,false,p2146,b2146⟩ (.node 30965274 ⟨3,3,false,p2062,b2062⟩ (.node 18712971 ⟨3,3,false,p1996,b1996⟩ (.node 14628870 ⟨3,3,false,p1995,b1995⟩ (.node 10544769 ⟨3,3,false,p1994,b1994⟩ .empty .empty) .empty) (.node 22797072 ⟨3,4,false,p1997,b1997⟩ .empty .empty)) (.node 39133476 ⟨3,3,false,p2064,b2064⟩ (.node 35049375 ⟨3,3,false,p2063,b2063⟩ .empty .empty) (.node 43217577 ⟨3,4,false,p2065,b2065⟩ .empty .empty))) (.node 71806284 ⟨3,3,false,p2246,b2246⟩ (.node 59553981 ⟨3,3,false,p2148,b2148⟩ (.node 55469880 ⟨3,3,false,p2147,b2147⟩ .empty .empty) (.node 63638082 ⟨3,4,false,p2149,b2149⟩ .empty .empty)) (.node 79974486 ⟨3,3,false,p2248,b2248⟩ (.node 75890385 ⟨3,3,false,p2247,b2247⟩ .empty .empty) (.node 84058587 ⟨3,4,false,p2329,b2329⟩ .empty .empty))))
theorem b1993 : SubtreeBound4 4 3 false p1993 :=
  checkPartition4_sound d1993 _ _ _ _ (by decide +kernel)
noncomputable def p2508 : PartialMachine 4 := unpackPartial4 2960010
noncomputable def d2508 : SubtreeDB4 := (.node 1032153462 ⟨3,4,false,p2757,b2757⟩ (.node 603322857 ⟨3,4,false,p2513,b2513⟩ (.node 346024494 ⟨3,4,false,p2511,b2511⟩ (.node 260258373 ⟨3,4,false,p2510,b2510⟩ (.node 174492252 ⟨3,4,false,p2509,b2509⟩ .empty .empty) .empty) (.node 431790615 ⟨3,4,false,p2512,b2512⟩ .empty .empty)) (.node 774855099 ⟨3,4,false,p2627,b2627⟩ (.node 689088978 ⟨3,4,false,p2626,b2626⟩ .empty .empty) (.node 860621220 ⟨3,4,false,p2660,b2660⟩ .empty .empty))) (.node 1460984067 ⟨3,4,false,p2809,b2809⟩ (.node 1203685704 ⟨3,4,false,p2807,b2807⟩ (.node 1117919583 ⟨3,4,false,p2806,b2806⟩ .empty .empty) (.node 1289451825 ⟨3,4,false,p2808,b2808⟩ .empty .empty)) (.node 1632516309 ⟨3,4,false,p3051,b3051⟩ (.node 1546750188 ⟨3,4,false,p3018,b3018⟩ .empty .empty) (.node 1718282430 ⟨3,4,false,p3180,b3180⟩ .empty .empty))))
theorem b2508 : SubtreeBound4 4 4 false p2508 :=
  checkPartition4_sound d2508 _ _ _ _ (by decide +kernel)
noncomputable def p3341 : PartialMachine 4 := unpackPartial4 3348972
noncomputable def d3341 : SubtreeDB4 := (.node 52358184 ⟨3,3,false,p3750,b3750⟩ (.node 31937679 ⟨3,3,false,p3586,b3586⟩ (.node 19685376 ⟨3,3,false,p3424,b3424⟩ (.node 15601275 ⟨3,3,false,p3423,b3423⟩ (.node 11517174 ⟨3,3,false,p3342,b3342⟩ .empty .empty) .empty) (.node 23769477 ⟨3,4,false,p3425,b3425⟩ .empty .empty)) (.node 40105881 ⟨3,3,false,p3588,b3588⟩ (.node 36021780 ⟨3,3,false,p3587,b3587⟩ .empty .empty) (.node 44189982 ⟨3,4,false,p3669,b3669⟩ .empty .empty))) (.node 72778689 ⟨3,3,false,p4106,b4106⟩ (.node 60526386 ⟨3,3,false,p3832,b3832⟩ (.node 56442285 ⟨3,3,false,p3831,b3831⟩ .empty .empty) (.node 64610487 ⟨3,4,false,p3913,b3913⟩ .empty .empty)) (.node 80946891 ⟨3,3,false,p4108,b4108⟩ (.node 76862790 ⟨3,3,false,p4107,b4107⟩ .empty .empty) (.node 85030992 ⟨3,4,false,p4189,b4189⟩ .empty .empty))))
theorem b3341 : SubtreeBound4 4 3 false p3341 :=
  checkPartition4_sound d3341 _ _ _ _ (by decide +kernel)
noncomputable def p4303 : PartialMachine 4 := unpackPartial4 3737934
noncomputable def d4303 : SubtreeDB4 := (.node 52747146 ⟨3,3,false,p4664,b4664⟩ (.node 32326641 ⟨3,3,false,p4564,b4564⟩ (.node 20074338 ⟨3,3,false,p4386,b4386⟩ (.node 15990237 ⟨3,3,false,p4385,b4385⟩ (.node 11906136 ⟨3,3,false,p4304,b4304⟩ .empty .empty) .empty) (.node 24158439 ⟨3,4,false,p4387,b4387⟩ .empty .empty)) (.node 40494843 ⟨3,3,false,p4566,b4566⟩ (.node 36410742 ⟨3,3,false,p4565,b4565⟩ .empty .empty) (.node 44578944 ⟨3,4,false,p4567,b4567⟩ .empty .empty))) (.node 73167651 ⟨3,3,false,p4972,b4972⟩ (.node 60915348 ⟨3,3,false,p4746,b4746⟩ (.node 56831247 ⟨3,3,false,p4745,b4745⟩ .empty .empty) (.node 64999449 ⟨3,4,false,p4747,b4747⟩ .empty .empty)) (.node 81335853 ⟨3,3,false,p4974,b4974⟩ (.node 77251752 ⟨3,3,false,p4973,b4973⟩ .empty .empty) (.node 85419954 ⟨3,4,false,p4975,b4975⟩ .empty .empty))))
theorem b4303 : SubtreeBound4 4 3 false p4303 :=
  checkPartition4_sound d4303 _ _ _ _ (by decide +kernel)
noncomputable def p5104 : PartialMachine 4 := unpackPartial4 3932415
noncomputable def d5104 : SubtreeDB4 := (.node 1033125867 ⟨3,4,false,p5657,b5657⟩ (.node 604295262 ⟨3,4,false,p5365,b5365⟩ (.node 346996899 ⟨3,4,false,p5219,b5219⟩ (.node 261230778 ⟨3,4,false,p5218,b5218⟩ (.node 175464657 ⟨3,4,false,p5105,b5105⟩ .empty .empty) .empty) (.node 432763020 ⟨3,4,false,p5284,b5284⟩ .empty .empty)) (.node 775827504 ⟨3,4,false,p5527,b5527⟩ (.node 690061383 ⟨3,4,false,p5446,b5446⟩ .empty .empty) (.node 861593625 ⟨3,4,false,p5576,b5576⟩ .empty .empty))) (.node 1461956472 ⟨3,4,false,p6093,b6093⟩ (.node 1204658109 ⟨3,4,false,p5835,b5835⟩ (.node 1118891988 ⟨3,4,false,p5834,b5834⟩ .empty .empty) (.node 1290424230 ⟨3,4,false,p5964,b5964⟩ .empty .empty)) (.node 1633488714 ⟨3,4,false,p6463,b6463⟩ (.node 1547722593 ⟨3,4,false,p6334,b6334⟩ .empty .empty) (.node 1719254835 ⟨3,4,false,p6560,b6560⟩ .empty .empty))))
theorem b5104 : SubtreeBound4 4 4 false p5104 :=
  checkPartition4_sound d5104 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part157
