import SchneewolfMath.BusyBeaver.BB4.Part180Join000
import SchneewolfMath.BusyBeaver.BB4.Part180Join001
import SchneewolfMath.BusyBeaver.BB4.Part180Join002
import SchneewolfMath.BusyBeaver.BB4.Part180Join003
import SchneewolfMath.BusyBeaver.BB4.Part180Tree000
import SchneewolfMath.BusyBeaver.BB4.Part180Tree001
import SchneewolfMath.BusyBeaver.BB4.Part180Tree002
import SchneewolfMath.BusyBeaver.BB4.Part180Tree003
import SchneewolfMath.BusyBeaver.BB4.Part180Tree004
import SchneewolfMath.BusyBeaver.BB4.Part180Tree005
import SchneewolfMath.BusyBeaver.BB4.Part180Tree006
import SchneewolfMath.BusyBeaver.BB4.Part180Tree008
import SchneewolfMath.BusyBeaver.BB4.Part180Tree009
import SchneewolfMath.BusyBeaver.BB4.Part180Tree010
import SchneewolfMath.BusyBeaver.BB4.Part180Tree012
import SchneewolfMath.BusyBeaver.BB4.Part180Tree013
import SchneewolfMath.BusyBeaver.BB4.Part180Tree014
import SchneewolfMath.BusyBeaver.BB4.Part180Tree015
import SchneewolfMath.BusyBeaver.BB4.Part180Tree016
import SchneewolfMath.BusyBeaver.BB4.Part180Tree017
import SchneewolfMath.BusyBeaver.BB4.Part180Tree018
import SchneewolfMath.BusyBeaver.BB4.Part180Tree019
import SchneewolfMath.BusyBeaver.BB4.Part180Tree021
import SchneewolfMath.BusyBeaver.BB4.Part180Tree022
import SchneewolfMath.BusyBeaver.BB4.Part180Tree023
import SchneewolfMath.BusyBeaver.BB4.Part180Tree024
import SchneewolfMath.BusyBeaver.BB4.Part180Tree025
import SchneewolfMath.BusyBeaver.BB4.Part180Tree026
import SchneewolfMath.BusyBeaver.BB4.Part180Tree027
import SchneewolfMath.BusyBeaver.BB4.Part180Tree028
import SchneewolfMath.BusyBeaver.BB4.Part180Tree031
import SchneewolfMath.BusyBeaver.BB4.Part180Tree033
import SchneewolfMath.BusyBeaver.BB4.Part180Tree034
import SchneewolfMath.BusyBeaver.BB4.Part180Tree035
import SchneewolfMath.BusyBeaver.BB4.Part180Tree036
import SchneewolfMath.BusyBeaver.BB4.Part180Tree037
import SchneewolfMath.BusyBeaver.BB4.Part180Tree038
import SchneewolfMath.BusyBeaver.BB4.Part180Tree040
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part180
noncomputable def p1 : PartialMachine 4 := unpackPartial4 73538532
noncomputable def d1 : SubtreeDB4 := (.node 73538784 ⟨3,3,false,p602,b602⟩ (.node 73538679 ⟨3,3,false,p310,b310⟩ (.node 73538616 ⟨3,3,false,p84,b84⟩ (.node 73538595 ⟨3,3,false,p3,b3⟩ (.node 73538574 ⟨3,3,false,p2,b2⟩ .empty .empty) .empty) (.node 73538637 ⟨3,4,false,p165,b165⟩ .empty .empty)) (.node 73538721 ⟨3,3,false,p392,b392⟩ (.node 73538700 ⟨3,3,false,p311,b311⟩ .empty .empty) (.node 73538742 ⟨3,4,false,p473,b473⟩ .empty .empty))) (.node 73538889 ⟨3,3,false,p910,b910⟩ (.node 73538826 ⟨3,3,false,p684,b684⟩ (.node 73538805 ⟨3,3,false,p603,b603⟩ .empty .empty) (.node 73538847 ⟨3,4,false,p765,b765⟩ .empty .empty)) (.node 73538931 ⟨3,3,false,p912,b912⟩ (.node 73538910 ⟨3,3,false,p911,b911⟩ .empty .empty) (.node 73538952 ⟨3,4,false,p993,b993⟩ .empty .empty))))
theorem b1 : SubtreeBound4 4 3 false p1 :=
  checkPartition4_sound d1 _ _ _ _ (by decide +kernel)
noncomputable def p1106 : PartialMachine 4 := unpackPartial4 73547793
noncomputable def d1106 : SubtreeDB4 := (.node 75881565 ⟨3,3,false,p1387,b1387⟩ (.node 74909160 ⟨3,3,false,p1175,b1175⟩ (.node 74325717 ⟨3,3,false,p1109,b1109⟩ (.node 74131236 ⟨3,3,false,p1108,b1108⟩ (.node 73936755 ⟨3,3,false,p1107,b1107⟩ .empty .empty) .empty) (.node 74520198 ⟨3,4,false,p1110,b1110⟩ .empty .empty)) (.node 75298122 ⟨3,3,false,p1257,b1257⟩ (.node 75103641 ⟨3,3,false,p1256,b1256⟩ .empty .empty) (.node 75492603 ⟨3,4,false,p1258,b1258⟩ .empty .empty))) (.node 76853970 ⟨3,3,false,p1471,b1471⟩ (.node 76270527 ⟨3,3,false,p1389,b1389⟩ (.node 76076046 ⟨3,3,false,p1388,b1388⟩ .empty .empty) (.node 76465008 ⟨3,4,false,p1390,b1390⟩ .empty .empty)) (.node 77242932 ⟨3,3,false,p1553,b1553⟩ (.node 77048451 ⟨3,3,false,p1552,b1552⟩ .empty .empty) (.node 77437413 ⟨3,4,false,p1554,b1554⟩ .empty .empty))))
theorem b1106 : SubtreeBound4 4 3 false p1106 :=
  checkPartition4_sound d1106 _ _ _ _ (by decide +kernel)
noncomputable def p1700 : PartialMachine 4 := unpackPartial4 73566315
noncomputable def d1700 : SubtreeDB4 := (.node 21686628807 ⟨3,4,false,p2381,b2381⟩ (.node 12681186102 ⟨3,4,false,p2057,b2057⟩ (.node 7277920479 ⟨3,4,false,p1831,b1831⟩ (.node 5476831938 ⟨3,4,false,p1702,b1702⟩ (.node 3675743397 ⟨3,4,false,p1701,b1701⟩ .empty .empty) .empty) (.node 9079009020 ⟨3,4,false,p1928,b1928⟩ .empty .empty)) (.node 16283363184 ⟨3,4,false,p2155,b2155⟩ (.node 14482274643 ⟨3,4,false,p2058,b2058⟩ .empty .empty) (.node 18084451725 ⟨3,4,false,p2252,b2252⟩ .empty .empty))) (.node 30692071512 ⟨3,4,false,p2737,b2737⟩ (.node 25288805889 ⟨3,4,false,p2511,b2511⟩ (.node 23487717348 ⟨3,4,false,p2382,b2382⟩ .empty .empty) (.node 27089894430 ⟨3,4,false,p2608,b2608⟩ .empty .empty)) (.node 34294248594 ⟨3,4,false,p2739,b2739⟩ (.node 32493160053 ⟨3,4,false,p2738,b2738⟩ .empty .empty) (.node 36095337135 ⟨3,4,false,p2868,b2868⟩ .empty .empty))))
theorem b1700 : SubtreeBound4 4 4 false p1700 :=
  checkPartition4_sound d1700 _ _ _ _ (by decide +kernel)
noncomputable def p2998 : PartialMachine 4 := unpackPartial4 73594098
noncomputable def d2998 : SubtreeDB4 := (.node 75927870 ⟨3,3,false,p3487,b3487⟩ (.node 74955465 ⟨3,3,false,p3275,b3275⟩ (.node 74372022 ⟨3,3,false,p3081,b3081⟩ (.node 74177541 ⟨3,3,false,p3080,b3080⟩ (.node 73983060 ⟨3,3,false,p2999,b2999⟩ .empty .empty) .empty) (.node 74566503 ⟨3,4,false,p3082,b3082⟩ .empty .empty)) (.node 75344427 ⟨3,3,false,p3357,b3357⟩ (.node 75149946 ⟨3,3,false,p3356,b3356⟩ .empty .empty) (.node 75538908 ⟨3,4,false,p3358,b3358⟩ .empty .empty))) (.node 76900275 ⟨3,3,false,p3811,b3811⟩ (.node 76316832 ⟨3,3,false,p3569,b3569⟩ (.node 76122351 ⟨3,3,false,p3568,b3568⟩ .empty .empty) (.node 76511313 ⟨3,4,false,p3570,b3570⟩ .empty .empty)) (.node 77289237 ⟨3,3,false,p3893,b3893⟩ (.node 77094756 ⟨3,3,false,p3892,b3892⟩ .empty .empty) (.node 77483718 ⟨3,4,false,p3894,b3894⟩ .empty .empty))))
theorem b2998 : SubtreeBound4 4 3 false p2998 :=
  checkPartition4_sound d2998 _ _ _ _ (by decide +kernel)
noncomputable def p4039 : PartialMachine 4 := unpackPartial4 73603359
noncomputable def d4039 : SubtreeDB4 := (.node 75937131 ⟨3,3,false,p4272,b4272⟩ (.node 74964726 ⟨3,3,false,p4156,b4156⟩ (.node 74381283 ⟨3,3,false,p4042,b4042⟩ (.node 74186802 ⟨3,3,false,p4041,b4041⟩ (.node 73992321 ⟨3,3,false,p4040,b4040⟩ .empty .empty) .empty) (.node 74575764 ⟨3,4,false,p4043,b4043⟩ .empty .empty)) (.node 75353688 ⟨3,3,false,p4158,b4158⟩ (.node 75159207 ⟨3,3,false,p4157,b4157⟩ .empty .empty) (.node 75548169 ⟨3,4,false,p4159,b4159⟩ .empty .empty))) (.node 76909536 ⟨3,3,false,p4420,b4420⟩ (.node 76326093 ⟨3,3,false,p4274,b4274⟩ (.node 76131612 ⟨3,3,false,p4273,b4273⟩ .empty .empty) (.node 76520574 ⟨3,4,false,p4275,b4275⟩ .empty .empty)) (.node 77298498 ⟨3,3,false,p4422,b4422⟩ (.node 77104017 ⟨3,3,false,p4421,b4421⟩ .empty .empty) (.node 77492979 ⟨3,4,false,p4423,b4423⟩ .empty .empty))))
theorem b4039 : SubtreeBound4 4 3 false p4039 :=
  checkPartition4_sound d4039 _ _ _ _ (by decide +kernel)
noncomputable def p4520 : PartialMachine 4 := unpackPartial4 73612620
noncomputable def d4520 : SubtreeDB4 := (.node 1102806072 ⟨3,4,false,p4977,b4977⟩ (.node 673975467 ⟨3,4,false,p4749,b4749⟩ (.node 416677104 ⟨3,4,false,p4523,b4523⟩ (.node 330910983 ⟨3,4,false,p4522,b4522⟩ (.node 245144862 ⟨3,4,false,p4521,b4521⟩ .empty .empty) .empty) (.node 502443225 ⟨3,4,false,p4620,b4620⟩ .empty .empty)) (.node 845507709 ⟨3,4,false,p4927,b4927⟩ (.node 759741588 ⟨3,4,false,p4750,b4750⟩ .empty .empty) (.node 931273830 ⟨3,4,false,p4976,b4976⟩ .empty .empty))) (.node 1531636677 ⟨3,4,false,p5477,b5477⟩ (.node 1274338314 ⟨3,4,false,p5123,b5123⟩ (.node 1188572193 ⟨3,4,false,p4978,b4978⟩ .empty .empty) (.node 1360104435 ⟨3,4,false,p5316,b5316⟩ .empty .empty)) (.node 1703168919 ⟨3,4,false,p5479,b5479⟩ (.node 1617402798 ⟨3,4,false,p5478,b5478⟩ .empty .empty) (.node 1788935040 ⟨3,4,false,p5576,b5576⟩ .empty .empty))))
theorem b4520 : SubtreeBound4 4 4 false p4520 :=
  checkPartition4_sound d4520 _ _ _ _ (by decide +kernel)
noncomputable def p5577 : PartialMachine 4 := unpackPartial4 73631142
noncomputable def d5577 : SubtreeDB4 := (.node 73631394 ⟨3,3,false,p6114,b6114⟩ (.node 73631289 ⟨3,3,false,p5918,b5918⟩ (.node 73631226 ⟨3,3,false,p5660,b5660⟩ (.node 73631205 ⟨3,3,false,p5579,b5579⟩ (.node 73631184 ⟨3,3,false,p5578,b5578⟩ .empty .empty) .empty) (.node 73631247 ⟨3,4,false,p5741,b5741⟩ .empty .empty)) (.node 73631331 ⟨3,3,false,p5920,b5920⟩ (.node 73631310 ⟨3,3,false,p5919,b5919⟩ .empty .empty) (.node 73631352 ⟨3,4,false,p5921,b5921⟩ .empty .empty))) (.node 73631499 ⟨3,3,false,p6422,b6422⟩ (.node 73631436 ⟨3,3,false,p6196,b6196⟩ (.node 73631415 ⟨3,3,false,p6115,b6115⟩ .empty .empty) (.node 73631457 ⟨3,4,false,p6277,b6277⟩ .empty .empty)) (.node 73631541 ⟨3,3,false,p6424,b6424⟩ (.node 73631520 ⟨3,3,false,p6423,b6423⟩ .empty .empty) (.node 73631562 ⟨3,4,false,p6425,b6425⟩ .empty .empty))))
theorem b5577 : SubtreeBound4 4 3 false p5577 :=
  checkPartition4_sound d5577 _ _ _ _ (by decide +kernel)
noncomputable def p6570 : PartialMachine 4 := unpackPartial4 73640403
noncomputable def d6570 : SubtreeDB4 := (.node 75974175 ⟨3,3,false,p6851,b6851⟩ (.node 75001770 ⟨3,3,false,p6639,b6639⟩ (.node 74418327 ⟨3,3,false,p6573,b6573⟩ (.node 74223846 ⟨3,3,false,p6572,b6572⟩ (.node 74029365 ⟨3,3,false,p6571,b6571⟩ .empty .empty) .empty) (.node 74612808 ⟨3,4,false,p6574,b6574⟩ .empty .empty)) (.node 75390732 ⟨3,3,false,p6721,b6721⟩ (.node 75196251 ⟨3,3,false,p6720,b6720⟩ .empty .empty) (.node 75585213 ⟨3,4,false,p6722,b6722⟩ .empty .empty))) (.node 76946580 ⟨3,3,false,p6935,b6935⟩ (.node 76363137 ⟨3,3,false,p6853,b6853⟩ (.node 76168656 ⟨3,3,false,p6852,b6852⟩ .empty .empty) (.node 76557618 ⟨3,4,false,p6854,b6854⟩ .empty .empty)) (.node 77335542 ⟨3,3,false,p7017,b7017⟩ (.node 77141061 ⟨3,3,false,p7016,b7016⟩ .empty .empty) (.node 77530023 ⟨3,4,false,p7018,b7018⟩ .empty .empty))))
theorem b6570 : SubtreeBound4 4 3 false p6570 :=
  checkPartition4_sound d6570 _ _ _ _ (by decide +kernel)
noncomputable def p7164 : PartialMachine 4 := unpackPartial4 73658925
noncomputable def d7164 : SubtreeDB4 := (.node 21686721417 ⟨3,4,false,p7989,b7989⟩ (.node 12681278712 ⟨3,4,false,p7521,b7521⟩ (.node 7278013089 ⟨3,4,false,p7295,b7295⟩ (.node 5476924548 ⟨3,4,false,p7166,b7166⟩ (.node 3675836007 ⟨3,4,false,p7165,b7165⟩ .empty .empty) .empty) (.node 9079101630 ⟨3,4,false,p7392,b7392⟩ .empty .empty)) (.node 16283455794 ⟨3,4,false,p7859,b7859⟩ (.node 14482367253 ⟨3,4,false,p7714,b7714⟩ .empty .empty) (.node 18084544335 ⟨3,4,false,p7860,b7860⟩ .empty .empty))) (.node 30692164122 ⟨3,4,false,p8329,b8329⟩ (.node 25288898499 ⟨3,4,false,p8119,b8119⟩ (.node 23487809958 ⟨3,4,false,p7990,b7990⟩ .empty .empty) (.node 27089987040 ⟨3,4,false,p8216,b8216⟩ .empty .empty)) (.node 34294341204 ⟨3,4,false,p8459,b8459⟩ (.node 32493252663 ⟨3,4,false,p8458,b8458⟩ .empty .empty) (.node 36095429745 ⟨3,4,false,p8460,b8460⟩ .empty .empty))))
theorem b7164 : SubtreeBound4 4 4 false p7164 :=
  checkPartition4_sound d7164 _ _ _ _ (by decide +kernel)
noncomputable def p8559 : PartialMachine 4 := unpackPartial4 73695969
noncomputable def d8559 : SubtreeDB4 := (.node 76029741 ⟨3,3,false,p8888,b8888⟩ (.node 75057336 ⟨3,3,false,p8804,b8804⟩ (.node 74473893 ⟨3,3,false,p8642,b8642⟩ (.node 74279412 ⟨3,3,false,p8641,b8641⟩ (.node 74084931 ⟨3,3,false,p8560,b8560⟩ .empty .empty) .empty) (.node 74668374 ⟨3,4,false,p8643,b8643⟩ .empty .empty)) (.node 75446298 ⟨3,3,false,p8806,b8806⟩ (.node 75251817 ⟨3,3,false,p8805,b8805⟩ .empty .empty) (.node 75640779 ⟨3,4,false,p8807,b8807⟩ .empty .empty))) (.node 77002146 ⟨3,3,false,p9132,b9132⟩ (.node 76418703 ⟨3,3,false,p8970,b8970⟩ (.node 76224222 ⟨3,3,false,p8969,b8969⟩ .empty .empty) (.node 76613184 ⟨3,4,false,p8971,b8971⟩ .empty .empty)) (.node 77391108 ⟨3,3,false,p9134,b9134⟩ (.node 77196627 ⟨3,3,false,p9133,b9133⟩ .empty .empty) (.node 77585589 ⟨3,4,false,p9135,b9135⟩ .empty .empty))))
theorem b8559 : SubtreeBound4 4 3 false p8559 :=
  checkPartition4_sound d8559 _ _ _ _ (by decide +kernel)
noncomputable def p9232 : PartialMachine 4 := unpackPartial4 73705230
noncomputable def d9232 : SubtreeDB4 := (.node 1102898682 ⟨3,4,false,p9737,b9737⟩ (.node 674068077 ⟨3,4,false,p9493,b9493⟩ (.node 416769714 ⟨3,4,false,p9379,b9379⟩ (.node 331003593 ⟨3,4,false,p9378,b9378⟩ (.node 245237472 ⟨3,4,false,p9233,b9233⟩ .empty .empty) .empty) (.node 502535835 ⟨3,4,false,p9380,b9380⟩ .empty .empty)) (.node 845600319 ⟨3,4,false,p9687,b9687⟩ (.node 759834198 ⟨3,4,false,p9494,b9494⟩ .empty .empty) (.node 931366440 ⟨3,4,false,p9736,b9736⟩ .empty .empty))) (.node 1531729287 ⟨3,4,false,p10125,b10125⟩ (.node 1274430924 ⟨3,4,false,p10027,b10027⟩ (.node 1188664803 ⟨3,4,false,p9898,b9898⟩ .empty .empty) (.node 1360197045 ⟨3,4,false,p10028,b10028⟩ .empty .empty)) (.node 1703261529 ⟨3,4,false,p10127,b10127⟩ (.node 1617495408 ⟨3,4,false,p10126,b10126⟩ .empty .empty) (.node 1789027650 ⟨3,4,false,p10224,b10224⟩ .empty .empty))))
theorem b9232 : SubtreeBound4 4 4 false p9232 :=
  checkPartition4_sound d9232 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part180
