import SchneewolfMath.BusyBeaver.BB4.Part148Join000
import SchneewolfMath.BusyBeaver.BB4.Part148Join001
import SchneewolfMath.BusyBeaver.BB4.Part148Join002
import SchneewolfMath.BusyBeaver.BB4.Part148Join003
import SchneewolfMath.BusyBeaver.BB4.Part148Join004
import SchneewolfMath.BusyBeaver.BB4.Part148Tree000
import SchneewolfMath.BusyBeaver.BB4.Part148Tree001
import SchneewolfMath.BusyBeaver.BB4.Part148Tree002
import SchneewolfMath.BusyBeaver.BB4.Part148Tree003
import SchneewolfMath.BusyBeaver.BB4.Part148Tree004
import SchneewolfMath.BusyBeaver.BB4.Part148Tree005
import SchneewolfMath.BusyBeaver.BB4.Part148Tree006
import SchneewolfMath.BusyBeaver.BB4.Part148Tree007
import SchneewolfMath.BusyBeaver.BB4.Part148Tree009
import SchneewolfMath.BusyBeaver.BB4.Part148Tree010
import SchneewolfMath.BusyBeaver.BB4.Part148Tree011
import SchneewolfMath.BusyBeaver.BB4.Part148Tree012
import SchneewolfMath.BusyBeaver.BB4.Part148Tree013
import SchneewolfMath.BusyBeaver.BB4.Part148Tree014
import SchneewolfMath.BusyBeaver.BB4.Part148Tree015
import SchneewolfMath.BusyBeaver.BB4.Part148Tree016
import SchneewolfMath.BusyBeaver.BB4.Part148Tree017
import SchneewolfMath.BusyBeaver.BB4.Part148Tree019
import SchneewolfMath.BusyBeaver.BB4.Part148Tree020
import SchneewolfMath.BusyBeaver.BB4.Part148Tree021
import SchneewolfMath.BusyBeaver.BB4.Part148Tree022
import SchneewolfMath.BusyBeaver.BB4.Part148Tree023
import SchneewolfMath.BusyBeaver.BB4.Part148Tree024
import SchneewolfMath.BusyBeaver.BB4.Part148Tree025
import SchneewolfMath.BusyBeaver.BB4.Part148Tree026
import SchneewolfMath.BusyBeaver.BB4.Part148Tree027
import SchneewolfMath.BusyBeaver.BB4.Part148Tree028
import SchneewolfMath.BusyBeaver.BB4.Part148Tree029
import SchneewolfMath.BusyBeaver.BB4.Part148Tree030
import SchneewolfMath.BusyBeaver.BB4.Part148Tree031
import SchneewolfMath.BusyBeaver.BB4.Part148Tree032
import SchneewolfMath.BusyBeaver.BB4.Part148Tree034
import SchneewolfMath.BusyBeaver.BB4.Part148Tree036
import SchneewolfMath.BusyBeaver.BB4.Part148Tree037
import SchneewolfMath.BusyBeaver.BB4.Part148Tree038
import SchneewolfMath.BusyBeaver.BB4.Part148Tree039
import SchneewolfMath.BusyBeaver.BB4.Part148Tree041
import SchneewolfMath.BusyBeaver.BB4.Part148Tree042
import SchneewolfMath.BusyBeaver.BB4.Part148Tree044
import SchneewolfMath.BusyBeaver.BB4.Part148Tree045
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part148
noncomputable def p2 : PartialMachine 4 := unpackPartial4 12257802
noncomputable def d2 : SubtreeDB4 := (.node 12368934 ⟨3,3,false,p427,b427⟩ (.node 12322629 ⟨3,3,false,p231,b231⟩ (.node 12294846 ⟨3,3,false,p85,b85⟩ (.node 12285585 ⟨3,3,false,p84,b84⟩ (.node 12276324 ⟨3,3,false,p3,b3⟩ .empty .empty) .empty) (.node 12304107 ⟨3,4,false,p86,b86⟩ .empty .empty)) (.node 12341151 ⟨3,3,false,p233,b233⟩ (.node 12331890 ⟨3,3,false,p232,b232⟩ .empty .empty) (.node 12350412 ⟨3,4,false,p314,b314⟩ .empty .empty))) (.node 12415239 ⟨3,3,false,p607,b607⟩ (.node 12387456 ⟨3,3,false,p429,b429⟩ (.node 12378195 ⟨3,3,false,p428,b428⟩ .empty .empty) (.node 12396717 ⟨3,4,false,p430,b430⟩ .empty .empty)) (.node 12433761 ⟨3,3,false,p609,b609⟩ (.node 12424500 ⟨3,3,false,p608,b608⟩ .empty .empty) (.node 12443022 ⟨3,4,false,p690,b690⟩ .empty .empty))))
theorem b2 : SubtreeBound4 4 3 false p2 :=
  checkPartition4_sound d2 _ _ _ _ (by decide +kernel)
noncomputable def p803 : PartialMachine 4 := unpackPartial4 16341903
noncomputable def d803 : SubtreeDB4 := (.node 18675675 ⟨3,3,false,p1180,b1180⟩ (.node 17703270 ⟨3,3,false,p1000,b1000⟩ (.node 17119827 ⟨3,3,false,p886,b886⟩ (.node 16925346 ⟨3,3,false,p805,b805⟩ (.node 16730865 ⟨3,3,false,p804,b804⟩ .empty .empty) .empty) (.node 17314308 ⟨3,4,false,p887,b887⟩ .empty .empty)) (.node 18092232 ⟨3,3,false,p1082,b1082⟩ (.node 17897751 ⟨3,3,false,p1001,b1001⟩ .empty .empty) (.node 18286713 ⟨3,4,false,p1083,b1083⟩ .empty .empty))) (.node 19648080 ⟨3,3,false,p1472,b1472⟩ (.node 19064637 ⟨3,3,false,p1342,b1342⟩ (.node 18870156 ⟨3,3,false,p1261,b1261⟩ .empty .empty) (.node 19259118 ⟨3,4,false,p1343,b1343⟩ .empty .empty)) (.node 20037042 ⟨3,3,false,p1474,b1474⟩ (.node 19842561 ⟨3,3,false,p1473,b1473⟩ .empty .empty) (.node 20231523 ⟨3,4,false,p1475,b1475⟩ .empty .empty))))
theorem b803 : SubtreeBound4 4 3 false p803 :=
  checkPartition4_sound d803 _ _ _ _ (by decide +kernel)
noncomputable def p1572 : PartialMachine 4 := unpackPartial4 20426004
noncomputable def d1572 : SubtreeDB4 := (.node 1049619456 ⟨3,4,false,p1933,b1933⟩ (.node 620788851 ⟨3,4,false,p1753,b1753⟩ (.node 363490488 ⟨3,4,false,p1671,b1671⟩ (.node 277724367 ⟨3,4,false,p1574,b1574⟩ (.node 191958246 ⟨3,4,false,p1573,b1573⟩ .empty .empty) .empty) (.node 449256609 ⟨3,4,false,p1752,b1752⟩ .empty .empty)) (.node 792321093 ⟨3,4,false,p1851,b1851⟩ (.node 706554972 ⟨3,4,false,p1754,b1754⟩ .empty .empty) (.node 878087214 ⟨3,4,false,p1932,b1932⟩ .empty .empty))) (.node 1478450061 ⟨3,4,false,p2321,b2321⟩ (.node 1221151698 ⟨3,4,false,p2175,b2175⟩ (.node 1135385577 ⟨3,4,false,p2030,b2030⟩ .empty .empty) (.node 1306917819 ⟨3,4,false,p2320,b2320⟩ .empty .empty)) (.node 1649982303 ⟨3,4,false,p2323,b2323⟩ (.node 1564216182 ⟨3,4,false,p2322,b2322⟩ .empty .empty) (.node 1735748424 ⟨3,4,false,p2420,b2420⟩ .empty .empty))))
theorem b1572 : SubtreeBound4 4 4 false p1572 :=
  checkPartition4_sound d1572 _ _ _ _ (by decide +kernel)
noncomputable def p2422 : PartialMachine 4 := unpackPartial4 32678307
noncomputable def d2422 : SubtreeDB4 := (.node 32789439 ⟨3,3,false,p2863,b2863⟩ (.node 32743134 ⟨3,3,false,p2651,b2651⟩ (.node 32715351 ⟨3,3,false,p2505,b2505⟩ (.node 32706090 ⟨3,3,false,p2504,b2504⟩ (.node 32696829 ⟨3,3,false,p2423,b2423⟩ .empty .empty) .empty) (.node 32724612 ⟨3,4,false,p2506,b2506⟩ .empty .empty)) (.node 32761656 ⟨3,3,false,p2653,b2653⟩ (.node 32752395 ⟨3,3,false,p2652,b2652⟩ .empty .empty) (.node 32770917 ⟨3,4,false,p2734,b2734⟩ .empty .empty))) (.node 32835744 ⟨3,3,false,p3123,b3123⟩ (.node 32807961 ⟨3,3,false,p2865,b2865⟩ (.node 32798700 ⟨3,3,false,p2864,b2864⟩ .empty .empty) (.node 32817222 ⟨3,4,false,p2946,b2946⟩ .empty .empty)) (.node 32854266 ⟨3,3,false,p3125,b3125⟩ (.node 32845005 ⟨3,3,false,p3124,b3124⟩ .empty .empty) (.node 32863527 ⟨3,4,false,p3206,b3206⟩ .empty .empty))))
theorem b2422 : SubtreeBound4 4 3 false p2422 :=
  checkPartition4_sound d2422 _ _ _ _ (by decide +kernel)
noncomputable def p3319 : PartialMachine 4 := unpackPartial4 36762408
noncomputable def d3319 : SubtreeDB4 := (.node 39096180 ⟨3,3,false,p3680,b3680⟩ (.node 38123775 ⟨3,3,false,p3500,b3500⟩ (.node 37540332 ⟨3,3,false,p3402,b3402⟩ (.node 37345851 ⟨3,3,false,p3321,b3321⟩ (.node 37151370 ⟨3,3,false,p3320,b3320⟩ .empty .empty) .empty) (.node 37734813 ⟨3,4,false,p3403,b3403⟩ .empty .empty)) (.node 38512737 ⟨3,3,false,p3582,b3582⟩ (.node 38318256 ⟨3,3,false,p3501,b3501⟩ .empty .empty) (.node 38707218 ⟨3,4,false,p3583,b3583⟩ .empty .empty))) (.node 40068585 ⟨3,3,false,p3972,b3972⟩ (.node 39485142 ⟨3,3,false,p3842,b3842⟩ (.node 39290661 ⟨3,3,false,p3761,b3761⟩ .empty .empty) (.node 39679623 ⟨3,4,false,p3843,b3843⟩ .empty .empty)) (.node 40457547 ⟨3,3,false,p3974,b3974⟩ (.node 40263066 ⟨3,3,false,p3973,b3973⟩ .empty .empty) (.node 40652028 ⟨3,4,false,p3975,b3975⟩ .empty .empty))))
theorem b3319 : SubtreeBound4 4 3 false p3319 :=
  checkPartition4_sound d3319 _ _ _ _ (by decide +kernel)
noncomputable def p4072 : PartialMachine 4 := unpackPartial4 40846509
noncomputable def d4072 : SubtreeDB4 := (.node 1070039961 ⟨3,4,false,p4465,b4465⟩ (.node 641209356 ⟨3,4,false,p4269,b4269⟩ (.node 383910993 ⟨3,4,false,p4187,b4187⟩ (.node 298144872 ⟨3,4,false,p4074,b4074⟩ (.node 212378751 ⟨3,4,false,p4073,b4073⟩ .empty .empty) .empty) (.node 469677114 ⟨3,4,false,p4268,b4268⟩ .empty .empty)) (.node 812741598 ⟨3,4,false,p4383,b4383⟩ (.node 726975477 ⟨3,4,false,p4270,b4270⟩ .empty .empty) (.node 898507719 ⟨3,4,false,p4464,b4464⟩ .empty .empty))) (.node 1498870566 ⟨3,4,false,p4901,b4901⟩ (.node 1241572203 ⟨3,4,false,p4755,b4755⟩ (.node 1155806082 ⟨3,4,false,p4578,b4578⟩ .empty .empty) (.node 1327338324 ⟨3,4,false,p4900,b4900⟩ .empty .empty)) (.node 1670402808 ⟨3,4,false,p4903,b4903⟩ (.node 1584636687 ⟨3,4,false,p4902,b4902⟩ .empty .empty) (.node 1756168929 ⟨3,4,false,p5016,b5016⟩ .empty .empty))))
theorem b4072 : SubtreeBound4 4 4 false p4072 :=
  checkPartition4_sound d4072 _ _ _ _ (by decide +kernel)
noncomputable def p5017 : PartialMachine 4 := unpackPartial4 49014711
noncomputable def d5017 : SubtreeDB4 := (.node 49125843 ⟨3,3,false,p5458,b5458⟩ (.node 49079538 ⟨3,3,false,p5246,b5246⟩ (.node 49051755 ⟨3,3,false,p5100,b5100⟩ (.node 49042494 ⟨3,3,false,p5099,b5099⟩ (.node 49033233 ⟨3,3,false,p5018,b5018⟩ .empty .empty) .empty) (.node 49061016 ⟨3,4,false,p5101,b5101⟩ .empty .empty)) (.node 49098060 ⟨3,3,false,p5248,b5248⟩ (.node 49088799 ⟨3,3,false,p5247,b5247⟩ .empty .empty) (.node 49107321 ⟨3,4,false,p5329,b5329⟩ .empty .empty))) (.node 49172148 ⟨3,3,false,p5622,b5622⟩ (.node 49144365 ⟨3,3,false,p5460,b5460⟩ (.node 49135104 ⟨3,3,false,p5459,b5459⟩ .empty .empty) (.node 49153626 ⟨3,4,false,p5461,b5461⟩ .empty .empty)) (.node 49190670 ⟨3,3,false,p5624,b5624⟩ (.node 49181409 ⟨3,3,false,p5623,b5623⟩ .empty .empty) (.node 49199931 ⟨3,4,false,p5705,b5705⟩ .empty .empty))))
theorem b5017 : SubtreeBound4 4 3 false p5017 :=
  checkPartition4_sound d5017 _ _ _ _ (by decide +kernel)
noncomputable def p5834 : PartialMachine 4 := unpackPartial4 53098812
noncomputable def d5834 : SubtreeDB4 := (.node 53209944 ⟨3,3,false,p6339,b6339⟩ (.node 53163639 ⟨3,3,false,p6063,b6063⟩ (.node 53135856 ⟨3,3,false,p5917,b5917⟩ (.node 53126595 ⟨3,3,false,p5916,b5916⟩ (.node 53117334 ⟨3,3,false,p5835,b5835⟩ .empty .empty) .empty) (.node 53145117 ⟨3,4,false,p5918,b5918⟩ .empty .empty)) (.node 53182161 ⟨3,3,false,p6145,b6145⟩ (.node 53172900 ⟨3,3,false,p6144,b6144⟩ .empty .empty) (.node 53191422 ⟨3,4,false,p6146,b6146⟩ .empty .empty))) (.node 53256249 ⟨3,3,false,p6487,b6487⟩ (.node 53228466 ⟨3,3,false,p6341,b6341⟩ (.node 53219205 ⟨3,3,false,p6340,b6340⟩ .empty .empty) (.node 53237727 ⟨3,4,false,p6342,b6342⟩ .empty .empty)) (.node 53274771 ⟨3,3,false,p6569,b6569⟩ (.node 53265510 ⟨3,3,false,p6568,b6568⟩ .empty .empty) (.node 53284032 ⟨3,4,false,p6570,b6570⟩ .empty .empty))))
theorem b5834 : SubtreeBound4 4 3 false p5834 :=
  checkPartition4_sound d5834 _ _ _ _ (by decide +kernel)
noncomputable def p6731 : PartialMachine 4 := unpackPartial4 57182913
noncomputable def d6731 : SubtreeDB4 := (.node 59516685 ⟨3,3,false,p7252,b7252⟩ (.node 58544280 ⟨3,3,false,p6976,b6976⟩ (.node 57960837 ⟨3,3,false,p6814,b6814⟩ (.node 57766356 ⟨3,3,false,p6733,b6733⟩ (.node 57571875 ⟨3,3,false,p6732,b6732⟩ .empty .empty) .empty) (.node 58155318 ⟨3,4,false,p6815,b6815⟩ .empty .empty)) (.node 58933242 ⟨3,3,false,p7058,b7058⟩ (.node 58738761 ⟨3,3,false,p6977,b6977⟩ .empty .empty) (.node 59127723 ⟨3,4,false,p7059,b7059⟩ .empty .empty))) (.node 60489090 ⟨3,3,false,p7560,b7560⟩ (.node 59905647 ⟨3,3,false,p7414,b7414⟩ (.node 59711166 ⟨3,3,false,p7333,b7333⟩ .empty .empty) (.node 60100128 ⟨3,4,false,p7415,b7415⟩ .empty .empty)) (.node 60878052 ⟨3,3,false,p7642,b7642⟩ (.node 60683571 ⟨3,3,false,p7561,b7561⟩ .empty .empty) (.node 61072533 ⟨3,4,false,p7643,b7643⟩ .empty .empty))))
theorem b6731 : SubtreeBound4 4 3 false p6731 :=
  checkPartition4_sound d6731 _ _ _ _ (by decide +kernel)
noncomputable def p7820 : PartialMachine 4 := unpackPartial4 61267014
noncomputable def d7820 : SubtreeDB4 := (.node 1090460466 ⟨3,4,false,p8373,b8373⟩ (.node 661629861 ⟨3,4,false,p8049,b8049⟩ (.node 404331498 ⟨3,4,false,p7919,b7919⟩ (.node 318565377 ⟨3,4,false,p7822,b7822⟩ (.node 232799256 ⟨3,4,false,p7821,b7821⟩ .empty .empty) .empty) (.node 490097619 ⟨3,4,false,p8048,b8048⟩ .empty .empty)) (.node 833162103 ⟨3,4,false,p8227,b8227⟩ (.node 747395982 ⟨3,4,false,p8130,b8130⟩ .empty .empty) (.node 918928224 ⟨3,4,false,p8228,b8228⟩ .empty .empty))) (.node 1519291071 ⟨3,4,false,p8777,b8777⟩ (.node 1261992708 ⟨3,4,false,p8631,b8631⟩ (.node 1176226587 ⟨3,4,false,p8518,b8518⟩ .empty .empty) (.node 1347758829 ⟨3,4,false,p8776,b8776⟩ .empty .empty)) (.node 1690823313 ⟨3,4,false,p8939,b8939⟩ (.node 1605057192 ⟨3,4,false,p8842,b8842⟩ .empty .empty) (.node 1776589434 ⟨3,4,false,p9148,b9148⟩ .empty .empty))))
theorem b7820 : SubtreeBound4 4 4 false p7820 :=
  checkPartition4_sound d7820 _ _ _ _ (by decide +kernel)
noncomputable def p9263 : PartialMachine 4 := unpackPartial4 77603418
noncomputable def d9263 : SubtreeDB4 := (.node 79937190 ⟨3,3,false,p9720,b9720⟩ (.node 78964785 ⟨3,3,false,p9540,b9540⟩ (.node 78381342 ⟨3,3,false,p9346,b9346⟩ (.node 78186861 ⟨3,3,false,p9265,b9265⟩ (.node 77992380 ⟨3,3,false,p9264,b9264⟩ .empty .empty) .empty) (.node 78575823 ⟨3,4,false,p9347,b9347⟩ .empty .empty)) (.node 79353747 ⟨3,3,false,p9622,b9622⟩ (.node 79159266 ⟨3,3,false,p9541,b9541⟩ .empty .empty) (.node 79548228 ⟨3,4,false,p9623,b9623⟩ .empty .empty))) (.node 80909595 ⟨3,3,false,p10044,b10044⟩ (.node 80326152 ⟨3,3,false,p9802,b9802⟩ (.node 80131671 ⟨3,3,false,p9721,b9721⟩ .empty .empty) (.node 80520633 ⟨3,4,false,p9803,b9803⟩ .empty .empty)) (.node 81298557 ⟨3,3,false,p10046,b10046⟩ (.node 81104076 ⟨3,3,false,p10045,b10045⟩ .empty .empty) (.node 81493038 ⟨3,4,false,p10047,b10047⟩ .empty .empty))))
theorem b9263 : SubtreeBound4 4 3 false p9263 :=
  checkPartition4_sound d9263 _ _ _ _ (by decide +kernel)
noncomputable def p10144 : PartialMachine 4 := unpackPartial4 81687519
noncomputable def d10144 : SubtreeDB4 := (.node 1110880971 ⟨3,4,false,p10697,b10697⟩ (.node 682050366 ⟨3,4,false,p10501,b10501⟩ (.node 424752003 ⟨3,4,false,p10355,b10355⟩ (.node 338985882 ⟨3,4,false,p10242,b10242⟩ (.node 253219761 ⟨3,4,false,p10145,b10145⟩ .empty .empty) .empty) (.node 510518124 ⟨3,4,false,p10356,b10356⟩ .empty .empty)) (.node 853582608 ⟨3,4,false,p10615,b10615⟩ (.node 767816487 ⟨3,4,false,p10502,b10502⟩ .empty .empty) (.node 939348729 ⟨3,4,false,p10696,b10696⟩ .empty .empty))) (.node 1539711576 ⟨3,4,false,p11213,b11213⟩ (.node 1282413213 ⟨3,4,false,p10875,b10875⟩ (.node 1196647092 ⟨3,4,false,p10698,b10698⟩ .empty .empty) (.node 1368179334 ⟨3,4,false,p11036,b11036⟩ .empty .empty)) (.node 1711243818 ⟨3,4,false,p11215,b11215⟩ (.node 1625477697 ⟨3,4,false,p11214,b11214⟩ .empty .empty) (.node 1797009939 ⟨3,4,false,p11328,b11328⟩ .empty .empty))))
theorem b10144 : SubtreeBound4 4 4 false p10144 :=
  checkPartition4_sound d10144 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part148
