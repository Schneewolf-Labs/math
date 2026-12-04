import SchneewolfMath.BusyBeaver.BB4.Part185Join000
import SchneewolfMath.BusyBeaver.BB4.Part185Join001
import SchneewolfMath.BusyBeaver.BB4.Part185Join002
import SchneewolfMath.BusyBeaver.BB4.Part185Join003
import SchneewolfMath.BusyBeaver.BB4.Part185Tree000
import SchneewolfMath.BusyBeaver.BB4.Part185Tree001
import SchneewolfMath.BusyBeaver.BB4.Part185Tree002
import SchneewolfMath.BusyBeaver.BB4.Part185Tree003
import SchneewolfMath.BusyBeaver.BB4.Part185Tree004
import SchneewolfMath.BusyBeaver.BB4.Part185Tree005
import SchneewolfMath.BusyBeaver.BB4.Part185Tree008
import SchneewolfMath.BusyBeaver.BB4.Part185Tree009
import SchneewolfMath.BusyBeaver.BB4.Part185Tree011
import SchneewolfMath.BusyBeaver.BB4.Part185Tree012
import SchneewolfMath.BusyBeaver.BB4.Part185Tree013
import SchneewolfMath.BusyBeaver.BB4.Part185Tree014
import SchneewolfMath.BusyBeaver.BB4.Part185Tree016
import SchneewolfMath.BusyBeaver.BB4.Part185Tree020
import SchneewolfMath.BusyBeaver.BB4.Part185Tree021
import SchneewolfMath.BusyBeaver.BB4.Part185Tree022
import SchneewolfMath.BusyBeaver.BB4.Part185Tree023
import SchneewolfMath.BusyBeaver.BB4.Part185Tree024
import SchneewolfMath.BusyBeaver.BB4.Part185Tree025
import SchneewolfMath.BusyBeaver.BB4.Part185Tree027
import SchneewolfMath.BusyBeaver.BB4.Part185Tree033
import SchneewolfMath.BusyBeaver.BB4.Part185Tree034
import SchneewolfMath.BusyBeaver.BB4.Part185Tree036
import SchneewolfMath.BusyBeaver.BB4.Part185Tree038
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part185
noncomputable def p2 : PartialMachine 4 := unpackPartial4 397422
noncomputable def d2 : SubtreeDB4 := (.node 508554 ⟨3,3,false,p139,b139⟩ (.node 462249 ⟨3,3,false,p87,b87⟩ (.node 434466 ⟨3,3,false,p5,b5⟩ (.node 425205 ⟨3,3,false,p4,b4⟩ (.node 415944 ⟨3,3,false,p3,b3⟩ .empty .empty) .empty) (.node 443727 ⟨3,4,false,p6,b6⟩ .empty .empty)) (.node 480771 ⟨3,3,false,p89,b89⟩ (.node 471510 ⟨3,3,false,p88,b88⟩ .empty .empty) (.node 490032 ⟨3,4,false,p90,b90⟩ .empty .empty))) (.node 554859 ⟨3,3,false,p463,b463⟩ (.node 527076 ⟨3,3,false,p221,b221⟩ (.node 517815 ⟨3,3,false,p140,b140⟩ .empty .empty) (.node 536337 ⟨3,4,false,p302,b302⟩ .empty .empty)) (.node 573381 ⟨3,3,false,p465,b465⟩ (.node 564120 ⟨3,3,false,p464,b464⟩ .empty .empty) (.node 582642 ⟨3,4,false,p466,b466⟩ .empty .empty))))
theorem b2 : SubtreeBound4 4 3 false p2 :=
  checkPartition4_sound d2 _ _ _ _ (by decide +kernel)
noncomputable def p563 : PartialMachine 4 := unpackPartial4 397443
noncomputable def d563 : SubtreeDB4 := (.node 49406655 ⟨3,3,false,p684,b684⟩ (.node 28986150 ⟨3,3,false,p648,b648⟩ (.node 16733847 ⟨3,3,false,p566,b566⟩ (.node 12649746 ⟨3,3,false,p565,b565⟩ (.node 8565645 ⟨3,3,false,p564,b564⟩ .empty .empty) .empty) (.node 20817948 ⟨3,4,false,p567,b567⟩ .empty .empty)) (.node 37154352 ⟨3,3,false,p650,b650⟩ (.node 33070251 ⟨3,3,false,p649,b649⟩ .empty .empty) (.node 41238453 ⟨3,4,false,p651,b651⟩ .empty .empty))) (.node 69827160 ⟨3,3,false,p1008,b1008⟩ (.node 57574857 ⟨3,3,false,p846,b846⟩ (.node 53490756 ⟨3,3,false,p765,b765⟩ .empty .empty) (.node 61658958 ⟨3,4,false,p847,b847⟩ .empty .empty)) (.node 77995362 ⟨3,3,false,p1010,b1010⟩ (.node 73911261 ⟨3,3,false,p1009,b1009⟩ .empty .empty) (.node 82079463 ⟨3,4,false,p1011,b1011⟩ .empty .empty))))
theorem b563 : SubtreeBound4 4 3 false p563 :=
  checkPartition4_sound d563 _ _ _ _ (by decide +kernel)
noncomputable def p1108 : PartialMachine 4 := unpackPartial4 397464
noncomputable def d1108 : SubtreeDB4 := (.node 21613459956 ⟨3,4,false,p1389,b1389⟩ (.node 12608017251 ⟨3,4,false,p1257,b1257⟩ (.node 7204751628 ⟨3,4,false,p1191,b1191⟩ (.node 5403663087 ⟨3,4,false,p1110,b1110⟩ (.node 3602574546 ⟨3,4,false,p1109,b1109⟩ .empty .empty) .empty) (.node 9005840169 ⟨3,4,false,p1192,b1192⟩ .empty .empty)) (.node 16210194333 ⟨3,4,false,p1323,b1323⟩ (.node 14409105792 ⟨3,4,false,p1258,b1258⟩ .empty .empty) (.node 18011282874 ⟨3,4,false,p1324,b1324⟩ .empty .empty))) (.node 30618902661 ⟨3,4,false,p2065,b2065⟩ (.node 25215637038 ⟨3,4,false,p1759,b1759⟩ (.node 23414548497 ⟨3,4,false,p1582,b1582⟩ .empty .empty) (.node 27016725579 ⟨3,4,false,p1920,b1920⟩ .empty .empty)) (.node 34221079743 ⟨3,4,false,p2067,b2067⟩ (.node 32419991202 ⟨3,4,false,p2066,b2066⟩ .empty .empty) (.node 36022168284 ⟨3,4,false,p2132,b2132⟩ .empty .empty))))
theorem b1108 : SubtreeBound4 4 4 false p1108 :=
  checkPartition4_sound d1108 _ _ _ _ (by decide +kernel)
noncomputable def p2232 : PartialMachine 4 := unpackPartial4 397569
noncomputable def d2232 : SubtreeDB4 := (.node 1029591021 ⟨3,4,false,p2305,b2305⟩ (.node 600760416 ⟨3,4,false,p2301,b2301⟩ (.node 343462053 ⟨3,4,false,p2235,b2235⟩ (.node 257695932 ⟨3,4,false,p2234,b2234⟩ (.node 171929811 ⟨3,4,false,p2233,b2233⟩ .empty .empty) .empty) (.node 429228174 ⟨3,4,false,p2236,b2236⟩ .empty .empty)) (.node 772292658 ⟨3,4,false,p2303,b2303⟩ (.node 686526537 ⟨3,4,false,p2302,b2302⟩ .empty .empty) (.node 858058779 ⟨3,4,false,p2304,b2304⟩ .empty .empty))) (.node 1458421626 ⟨3,4,false,p2869,b2869⟩ (.node 1201123263 ⟨3,4,false,p2547,b2547⟩ (.node 1115357142 ⟨3,4,false,p2434,b2434⟩ .empty .empty) (.node 1286889384 ⟨3,4,false,p2724,b2724⟩ .empty .empty)) (.node 1629953868 ⟨3,4,false,p2871,b2871⟩ (.node 1544187747 ⟨3,4,false,p2870,b2870⟩ .empty .empty) (.node 1715719989 ⟨3,4,false,p2872,b2872⟩ .empty .empty))))
theorem b2232 : SubtreeBound4 4 4 false p2232 :=
  checkPartition4_sound d2232 _ _ _ _ (by decide +kernel)
noncomputable def p2873 : PartialMachine 4 := unpackPartial4 397611
noncomputable def d2873 : SubtreeDB4 := (.node 508743 ⟨3,3,false,p3394,b3394⟩ (.node 462438 ⟨3,3,false,p3118,b3118⟩ (.node 434655 ⟨3,3,false,p2876,b2876⟩ (.node 425394 ⟨3,3,false,p2875,b2875⟩ (.node 416133 ⟨3,3,false,p2874,b2874⟩ .empty .empty) .empty) (.node 443916 ⟨3,4,false,p2957,b2957⟩ .empty .empty)) (.node 480960 ⟨3,3,false,p3120,b3120⟩ (.node 471699 ⟨3,3,false,p3119,b3119⟩ .empty .empty) (.node 490221 ⟨3,4,false,p3201,b3201⟩ .empty .empty))) (.node 555048 ⟨3,3,false,p3734,b3734⟩ (.node 527265 ⟨3,3,false,p3476,b3476⟩ (.node 518004 ⟨3,3,false,p3395,b3395⟩ .empty .empty) (.node 536526 ⟨3,4,false,p3557,b3557⟩ .empty .empty)) (.node 573570 ⟨3,3,false,p3736,b3736⟩ (.node 564309 ⟨3,3,false,p3735,b3735⟩ .empty .empty) (.node 582831 ⟨3,4,false,p3817,b3817⟩ .empty .empty))))
theorem b2873 : SubtreeBound4 4 3 false p2873 :=
  checkPartition4_sound d2873 _ _ _ _ (by decide +kernel)
noncomputable def p3994 : PartialMachine 4 := unpackPartial4 397632
noncomputable def d3994 : SubtreeDB4 := (.node 508764 ⟨3,3,false,p4787,b4787⟩ (.node 462459 ⟨3,3,false,p4367,b4367⟩ (.node 434676 ⟨3,3,false,p4157,b4157⟩ (.node 425415 ⟨3,3,false,p4076,b4076⟩ (.node 416154 ⟨3,3,false,p3995,b3995⟩ .empty .empty) .empty) (.node 443937 ⟨3,4,false,p4158,b4158⟩ .empty .empty)) (.node 480981 ⟨3,3,false,p4529,b4529⟩ (.node 471720 ⟨3,3,false,p4448,b4448⟩ .empty .empty) (.node 490242 ⟨3,4,false,p4610,b4610⟩ .empty .empty))) (.node 555069 ⟨3,3,false,p5223,b5223⟩ (.node 527286 ⟨3,3,false,p4949,b4949⟩ (.node 518025 ⟨3,3,false,p4868,b4868⟩ .empty .empty) (.node 536547 ⟨3,4,false,p5030,b5030⟩ .empty .empty)) (.node 573591 ⟨3,3,false,p5225,b5225⟩ (.node 564330 ⟨3,3,false,p5224,b5224⟩ .empty .empty) (.node 582852 ⟨3,4,false,p5306,b5306⟩ .empty .empty))))
theorem b3994 : SubtreeBound4 4 3 false p3994 :=
  checkPartition4_sound d3994 _ _ _ _ (by decide +kernel)
noncomputable def p5483 : PartialMachine 4 := unpackPartial4 397653
noncomputable def d5483 : SubtreeDB4 := (.node 49406865 ⟨3,3,false,p6036,b6036⟩ (.node 28986360 ⟨3,3,false,p5776,b5776⟩ (.node 16734057 ⟨3,3,false,p5566,b5566⟩ (.node 12649956 ⟨3,3,false,p5485,b5485⟩ (.node 8565855 ⟨3,3,false,p5484,b5484⟩ .empty .empty) .empty) (.node 20818158 ⟨3,4,false,p5567,b5567⟩ .empty .empty)) (.node 37154562 ⟨3,3,false,p5858,b5858⟩ (.node 33070461 ⟨3,3,false,p5777,b5777⟩ .empty .empty) (.node 41238663 ⟨3,4,false,p5859,b5859⟩ .empty .empty))) (.node 69827370 ⟨3,3,false,p6392,b6392⟩ (.node 57575067 ⟨3,3,false,p6198,b6198⟩ (.node 53490966 ⟨3,3,false,p6117,b6117⟩ .empty .empty) (.node 61659168 ⟨3,4,false,p6199,b6199⟩ .empty .empty)) (.node 77995572 ⟨3,3,false,p6474,b6474⟩ (.node 73911471 ⟨3,3,false,p6393,b6393⟩ .empty .empty) (.node 82079673 ⟨3,4,false,p6475,b6475⟩ .empty .empty))))
theorem b5483 : SubtreeBound4 4 3 false p5483 :=
  checkPartition4_sound d5483 _ _ _ _ (by decide +kernel)
noncomputable def p6636 : PartialMachine 4 := unpackPartial4 397674
noncomputable def d6636 : SubtreeDB4 := (.node 21613460166 ⟨3,4,false,p7701,b7701⟩ (.node 12608017461 ⟨3,4,false,p7121,b7121⟩ (.node 7204751838 ⟨3,4,false,p6959,b6959⟩ (.node 5403663297 ⟨3,4,false,p6798,b6798⟩ (.node 3602574756 ⟨3,4,false,p6637,b6637⟩ .empty .empty) .empty) (.node 9005840379 ⟨3,4,false,p6960,b6960⟩ .empty .empty)) (.node 16210194543 ⟨3,4,false,p7443,b7443⟩ (.node 14409106002 ⟨3,4,false,p7266,b7266⟩ .empty .empty) (.node 18011283084 ⟨3,4,false,p7604,b7604⟩ .empty .empty))) (.node 30618902871 ⟨3,4,false,p8377,b8377⟩ (.node 25215637248 ⟨3,4,false,p8103,b8103⟩ (.node 23414548707 ⟨3,4,false,p7910,b7910⟩ .empty .empty) (.node 27016725789 ⟨3,4,false,p8232,b8232⟩ .empty .empty)) (.node 34221079953 ⟨3,4,false,p8539,b8539⟩ (.node 32419991412 ⟨3,4,false,p8378,b8378⟩ .empty .empty) (.node 36022168494 ⟨3,4,false,p8684,b8684⟩ .empty .empty))))
theorem b6636 : SubtreeBound4 4 4 false p6636 :=
  checkPartition4_sound d6636 _ _ _ _ (by decide +kernel)
noncomputable def p8784 : PartialMachine 4 := unpackPartial4 397779
noncomputable def d8784 : SubtreeDB4 := (.node 1029591231 ⟨3,4,false,p9081,b9081⟩ (.node 600760626 ⟨3,4,false,p9077,b9077⟩ (.node 343462263 ⟨3,4,false,p8899,b8899⟩ (.node 257696142 ⟨3,4,false,p8786,b8786⟩ (.node 171930021 ⟨3,4,false,p8785,b8785⟩ .empty .empty) .empty) (.node 429228384 ⟨3,4,false,p8996,b8996⟩ .empty .empty)) (.node 772292868 ⟨3,4,false,p9079,b9079⟩ (.node 686526747 ⟨3,4,false,p9078,b9078⟩ .empty .empty) (.node 858058989 ⟨3,4,false,p9080,b9080⟩ .empty .empty))) (.node 1458421836 ⟨3,4,false,p9725,b9725⟩ (.node 1201123473 ⟨3,4,false,p9403,b9403⟩ (.node 1115357352 ⟨3,4,false,p9210,b9210⟩ .empty .empty) (.node 1286889594 ⟨3,4,false,p9564,b9564⟩ .empty .empty)) (.node 1629954078 ⟨3,4,false,p9727,b9727⟩ (.node 1544187957 ⟨3,4,false,p9726,b9726⟩ .empty .empty) (.node 1715720199 ⟨3,4,false,p9728,b9728⟩ .empty .empty))))
theorem b8784 : SubtreeBound4 4 4 false p8784 :=
  checkPartition4_sound d8784 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part185
