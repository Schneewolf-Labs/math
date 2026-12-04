import SchneewolfMath.BusyBeaver.BB4.Part061Join000
import SchneewolfMath.BusyBeaver.BB4.Part061Join001
import SchneewolfMath.BusyBeaver.BB4.Part061Join002
import SchneewolfMath.BusyBeaver.BB4.Part061Join003
import SchneewolfMath.BusyBeaver.BB4.Part061Tree000
import SchneewolfMath.BusyBeaver.BB4.Part061Tree001
import SchneewolfMath.BusyBeaver.BB4.Part061Tree004
import SchneewolfMath.BusyBeaver.BB4.Part061Tree005
import SchneewolfMath.BusyBeaver.BB4.Part061Tree007
import SchneewolfMath.BusyBeaver.BB4.Part061Tree008
import SchneewolfMath.BusyBeaver.BB4.Part061Tree009
import SchneewolfMath.BusyBeaver.BB4.Part061Tree011
import SchneewolfMath.BusyBeaver.BB4.Part061Tree012
import SchneewolfMath.BusyBeaver.BB4.Part061Tree014
import SchneewolfMath.BusyBeaver.BB4.Part061Tree015
import SchneewolfMath.BusyBeaver.BB4.Part061Tree018
import SchneewolfMath.BusyBeaver.BB4.Part061Tree020
import SchneewolfMath.BusyBeaver.BB4.Part061Tree028
import SchneewolfMath.BusyBeaver.BB4.Part061Tree029
import SchneewolfMath.BusyBeaver.BB4.Part061Tree031
import SchneewolfMath.BusyBeaver.BB4.Part061Tree036
import SchneewolfMath.BusyBeaver.BB4.Part061Tree038
import SchneewolfMath.BusyBeaver.BB4.Part061Tree039
import SchneewolfMath.BusyBeaver.BB4.Part061Tree043
import SchneewolfMath.BusyBeaver.BB4.Part061Tree044
import SchneewolfMath.BusyBeaver.BB4.Part061Tree045
import SchneewolfMath.BusyBeaver.BB4.Part061Tree047
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part061
noncomputable def p5 : PartialMachine 4 := unpackPartial4 603286244
noncomputable def d5 : SubtreeDB4 := (.node 603286496 ⟨3,4,false,p286,b286⟩ (.node 603286391 ⟨3,4,false,p74,b74⟩ (.node 603286328 ⟨3,4,false,p8,b8⟩ (.node 603286307 ⟨3,4,false,p7,b7⟩ (.node 603286286 ⟨3,4,false,p6,b6⟩ .empty .empty) .empty) (.node 603286349 ⟨3,4,false,p9,b9⟩ .empty .empty)) (.node 603286433 ⟨3,4,false,p140,b140⟩ (.node 603286412 ⟨3,4,false,p75,b75⟩ .empty .empty) (.node 603286454 ⟨3,4,false,p221,b221⟩ .empty .empty))) (.node 603286601 ⟨3,4,false,p386,b386⟩ (.node 603286538 ⟨3,4,false,p384,b384⟩ (.node 603286517 ⟨3,4,false,p383,b383⟩ .empty .empty) (.node 603286559 ⟨3,4,false,p385,b385⟩ .empty .empty)) (.node 603286643 ⟨3,4,false,p724,b724⟩ (.node 603286622 ⟨3,4,false,p547,b547⟩ .empty .empty) (.node 603286664 ⟨3,4,false,p917,b917⟩ .empty .empty))))
theorem b5 : SubtreeBound4 4 4 false p5 :=
  checkPartition4_sound d5 _ _ _ _ (by decide +kernel)
noncomputable def p1046 : PartialMachine 4 := unpackPartial4 689052365
noncomputable def d1046 : SubtreeDB4 := (.node 689163497 ⟨3,4,false,p1263,b1263⟩ (.node 689117192 ⟨3,4,false,p1051,b1051⟩ (.node 689089409 ⟨3,4,false,p1049,b1049⟩ (.node 689080148 ⟨3,4,false,p1048,b1048⟩ (.node 689070887 ⟨3,4,false,p1047,b1047⟩ .empty .empty) .empty) (.node 689098670 ⟨3,4,false,p1050,b1050⟩ .empty .empty)) (.node 689135714 ⟨3,4,false,p1133,b1133⟩ (.node 689126453 ⟨3,4,false,p1132,b1132⟩ .empty .empty) (.node 689144975 ⟨3,4,false,p1198,b1198⟩ .empty .empty))) (.node 689209802 ⟨3,4,false,p1267,b1267⟩ (.node 689182019 ⟨3,4,false,p1265,b1265⟩ (.node 689172758 ⟨3,4,false,p1264,b1264⟩ .empty .empty) (.node 689191280 ⟨3,4,false,p1266,b1266⟩ .empty .empty)) (.node 689228324 ⟨3,4,false,p1621,b1621⟩ (.node 689219063 ⟨3,4,false,p1460,b1460⟩ .empty .empty) (.node 689237585 ⟨3,4,false,p1830,b1830⟩ .empty .empty))))
theorem b1046 : SubtreeBound4 4 4 false p1046 :=
  checkPartition4_sound d1046 _ _ _ _ (by decide +kernel)
noncomputable def p1975 : PartialMachine 4 := unpackPartial4 774818486
noncomputable def d1975 : SubtreeDB4 := (.node 823827698 ⟨3,4,false,p2144,b2144⟩ (.node 803407193 ⟨3,4,false,p1980,b1980⟩ (.node 791154890 ⟨3,4,false,p1978,b1978⟩ (.node 787070789 ⟨3,4,false,p1977,b1977⟩ (.node 782986688 ⟨3,4,false,p1976,b1976⟩ .empty .empty) .empty) (.node 795238991 ⟨3,4,false,p1979,b1979⟩ .empty .empty)) (.node 811575395 ⟨3,4,false,p2094,b2094⟩ (.node 807491294 ⟨3,4,false,p2045,b2045⟩ .empty .empty) (.node 815659496 ⟨3,4,false,p2095,b2095⟩ .empty .empty))) (.node 844248203 ⟨3,4,false,p2260,b2260⟩ (.node 831995900 ⟨3,4,false,p2258,b2258⟩ (.node 827911799 ⟨3,4,false,p2257,b2257⟩ .empty .empty) (.node 836080001 ⟨3,4,false,p2259,b2259⟩ .empty .empty)) (.node 852416405 ⟨3,4,false,p2598,b2598⟩ (.node 848332304 ⟨3,4,false,p2469,b2469⟩ .empty .empty) (.node 856500506 ⟨3,4,false,p2743,b2743⟩ .empty .empty))))
theorem b1975 : SubtreeBound4 4 4 false p1975 :=
  checkPartition4_sound d1975 _ _ _ _ (by decide +kernel)
noncomputable def p2856 : PartialMachine 4 := unpackPartial4 860584607
noncomputable def d2856 : SubtreeDB4 := (.node 22473647099 ⟨3,4,false,p3025,b3025⟩ (.node 13468204394 ⟨3,4,false,p2861,b2861⟩ (.node 8064938771 ⟨3,4,false,p2859,b2859⟩ (.node 6263850230 ⟨3,4,false,p2858,b2858⟩ (.node 4462761689 ⟨3,4,false,p2857,b2857⟩ .empty .empty) .empty) (.node 9866027312 ⟨3,4,false,p2860,b2860⟩ .empty .empty)) (.node 17070381476 ⟨3,4,false,p2959,b2959⟩ (.node 15269292935 ⟨3,4,false,p2910,b2910⟩ .empty .empty) (.node 18871470017 ⟨3,4,false,p3024,b3024⟩ .empty .empty))) (.node 31479089804 ⟨3,4,false,p3141,b3141⟩ (.node 26075824181 ⟨3,4,false,p3139,b3139⟩ (.node 24274735640 ⟨3,4,false,p3138,b3138⟩ .empty .empty) (.node 27876912722 ⟨3,4,false,p3140,b3140⟩ .empty .empty)) (.node 35081266886 ⟨3,4,false,p3447,b3447⟩ (.node 33280178345 ⟨3,4,false,p3302,b3302⟩ .empty .empty) (.node 36882355427 ⟨3,4,false,p3576,b3576⟩ .empty .empty))))
theorem b2856 : SubtreeBound4 4 4 false p2856 :=
  checkPartition4_sound d2856 _ _ _ _ (by decide +kernel)
noncomputable def p3577 : PartialMachine 4 := unpackPartial4 1032116849
noncomputable def d3577 : SubtreeDB4 := (.node 1032227981 ⟨3,4,false,p3890,b3890⟩ (.node 1032181676 ⟨3,4,false,p3582,b3582⟩ (.node 1032153893 ⟨3,4,false,p3580,b3580⟩ (.node 1032144632 ⟨3,4,false,p3579,b3579⟩ (.node 1032135371 ⟨3,4,false,p3578,b3578⟩ .empty .empty) .empty) (.node 1032163154 ⟨3,4,false,p3581,b3581⟩ .empty .empty)) (.node 1032200198 ⟨3,4,false,p3680,b3680⟩ (.node 1032190937 ⟨3,4,false,p3679,b3679⟩ .empty .empty) (.node 1032209459 ⟨3,4,false,p3793,b3793⟩ .empty .empty))) (.node 1032274286 ⟨3,4,false,p3894,b3894⟩ (.node 1032246503 ⟨3,4,false,p3892,b3892⟩ (.node 1032237242 ⟨3,4,false,p3891,b3891⟩ .empty .empty) (.node 1032255764 ⟨3,4,false,p3893,b3893⟩ .empty .empty)) (.node 1032292808 ⟨3,4,false,p4264,b4264⟩ (.node 1032283547 ⟨3,4,false,p4103,b4103⟩ .empty .empty) (.node 1032302069 ⟨3,4,false,p4489,b4489⟩ .empty .empty))))
theorem b3577 : SubtreeBound4 4 4 false p3577 :=
  checkPartition4_sound d3577 _ _ _ _ (by decide +kernel)
noncomputable def p4733 : PartialMachine 4 := unpackPartial4 1460947454
noncomputable def d4733 : SubtreeDB4 := (.node 1460947706 ⟨3,4,false,p5638,b5638⟩ (.node 1460947601 ⟨3,4,false,p5106,b5106⟩ (.node 1460947538 ⟨3,4,false,p4848,b4848⟩ (.node 1460947517 ⟨3,4,false,p4735,b4735⟩ (.node 1460947496 ⟨3,4,false,p4734,b4734⟩ .empty .empty) .empty) (.node 1460947559 ⟨3,4,false,p4993,b4993⟩ .empty .empty)) (.node 1460947643 ⟨3,4,false,p5332,b5332⟩ (.node 1460947622 ⟨3,4,false,p5107,b5107⟩ .empty .empty) (.node 1460947664 ⟨3,4,false,p5509,b5509⟩ .empty .empty))) (.node 1460947811 ⟨3,4,false,p6106,b6106⟩ (.node 1460947748 ⟨3,4,false,p5864,b5864⟩ (.node 1460947727 ⟨3,4,false,p5751,b5751⟩ .empty .empty) (.node 1460947769 ⟨3,4,false,p5993,b5993⟩ .empty .empty)) (.node 1460947853 ⟨3,4,false,p6492,b6492⟩ (.node 1460947832 ⟨3,4,false,p6283,b6283⟩ .empty .empty) (.node 1460947874 ⟨3,4,false,p6717,b6717⟩ .empty .empty))))
theorem b4733 : SubtreeBound4 4 4 false p4733 :=
  checkPartition4_sound d4733 _ _ _ _ (by decide +kernel)
noncomputable def p6878 : PartialMachine 4 := unpackPartial4 1546713575
noncomputable def d6878 : SubtreeDB4 := (.node 1546824707 ⟨3,4,false,p7767,b7767⟩ (.node 1546778402 ⟨3,4,false,p7219,b7219⟩ (.node 1546750619 ⟨3,4,false,p6993,b6993⟩ (.node 1546741358 ⟨3,4,false,p6992,b6992⟩ (.node 1546732097 ⟨3,4,false,p6879,b6879⟩ .empty .empty) .empty) (.node 1546759880 ⟨3,4,false,p7074,b7074⟩ .empty .empty)) (.node 1546796924 ⟨3,4,false,p7413,b7413⟩ (.node 1546787663 ⟨3,4,false,p7412,b7412⟩ .empty .empty) (.node 1546806185 ⟨3,4,false,p7558,b7558⟩ .empty .empty))) (.node 1546871012 ⟨3,4,false,p8107,b8107⟩ (.node 1546843229 ⟨3,4,false,p7881,b7881⟩ (.node 1546833968 ⟨3,4,false,p7880,b7880⟩ .empty .empty) (.node 1546852490 ⟨3,4,false,p7978,b7978⟩ .empty .empty)) (.node 1546889534 ⟨3,4,false,p8477,b8477⟩ (.node 1546880273 ⟨3,4,false,p8316,b8316⟩ .empty .empty) (.node 1546898795 ⟨3,4,false,p8702,b8702⟩ .empty .empty))))
theorem b6878 : SubtreeBound4 4 4 false p6878 :=
  checkPartition4_sound d6878 _ _ _ _ (by decide +kernel)
noncomputable def p8911 : PartialMachine 4 := unpackPartial4 1632479696
noncomputable def d8911 : SubtreeDB4 := (.node 1681488908 ⟨3,4,false,p9608,b9608⟩ (.node 1661068403 ⟨3,4,false,p9220,b9220⟩ (.node 1648816100 ⟨3,4,false,p9138,b9138⟩ (.node 1644731999 ⟨3,4,false,p9041,b9041⟩ (.node 1640647898 ⟨3,4,false,p8912,b8912⟩ .empty .empty) .empty) (.node 1652900201 ⟨3,4,false,p9139,b9139⟩ .empty .empty)) (.node 1669236605 ⟨3,4,false,p9558,b9558⟩ (.node 1665152504 ⟨3,4,false,p9381,b9381⟩ .empty .empty) (.node 1673320706 ⟨3,4,false,p9559,b9559⟩ .empty .empty))) (.node 1701909413 ⟨3,4,false,p9948,b9948⟩ (.node 1689657110 ⟨3,4,false,p9850,b9850⟩ (.node 1685573009 ⟨3,4,false,p9753,b9753⟩ .empty .empty) (.node 1693741211 ⟨3,4,false,p9851,b9851⟩ .empty .empty)) (.node 1710077615 ⟨3,4,false,p10318,b10318⟩ (.node 1705993514 ⟨3,4,false,p10157,b10157⟩ .empty .empty) (.node 1714161716 ⟨3,4,false,p10463,b10463⟩ .empty .empty))))
theorem b8911 : SubtreeBound4 4 4 false p8911 :=
  checkPartition4_sound d8911 _ _ _ _ (by decide +kernel)
noncomputable def p10576 : PartialMachine 4 := unpackPartial4 1718245817
noncomputable def d10576 : SubtreeDB4 := (.node 23331308309 ⟨3,4,false,p11033,b11033⟩ (.node 14325865604 ⟨3,4,false,p10789,b10789⟩ (.node 8922599981 ⟨3,4,false,p10707,b10707⟩ (.node 7121511440 ⟨3,4,false,p10658,b10658⟩ (.node 5320422899 ⟨3,4,false,p10577,b10577⟩ .empty .empty) .empty) (.node 10723688522 ⟨3,4,false,p10788,b10788⟩ .empty .empty)) (.node 17928042686 ⟨3,4,false,p10967,b10967⟩ (.node 16126954145 ⟨3,4,false,p10870,b10870⟩ .empty .empty) (.node 19729131227 ⟨3,4,false,p11032,b11032⟩ .empty .empty))) (.node 32336751014 ⟨3,4,false,p11357,b11357⟩ (.node 26933485391 ⟨3,4,false,p11259,b11259⟩ (.node 25132396850 ⟨3,4,false,p11162,b11162⟩ .empty .empty) (.node 28734573932 ⟨3,4,false,p11356,b11356⟩ .empty .empty)) (.node 35938928096 ⟨3,4,false,p11663,b11663⟩ (.node 34137839555 ⟨3,4,false,p11518,b11518⟩ .empty .empty) (.node 37740016637 ⟨3,4,false,p11792,b11792⟩ .empty .empty))))
theorem b10576 : SubtreeBound4 4 4 false p10576 :=
  checkPartition4_sound d10576 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part061
