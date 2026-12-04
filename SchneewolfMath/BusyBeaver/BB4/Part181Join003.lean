import SchneewolfMath.BusyBeaver.BB4.Part181Join000
import SchneewolfMath.BusyBeaver.BB4.Part181Join001
import SchneewolfMath.BusyBeaver.BB4.Part181Join002
import SchneewolfMath.BusyBeaver.BB4.Part181Tree000
import SchneewolfMath.BusyBeaver.BB4.Part181Tree001
import SchneewolfMath.BusyBeaver.BB4.Part181Tree002
import SchneewolfMath.BusyBeaver.BB4.Part181Tree003
import SchneewolfMath.BusyBeaver.BB4.Part181Tree004
import SchneewolfMath.BusyBeaver.BB4.Part181Tree005
import SchneewolfMath.BusyBeaver.BB4.Part181Tree007
import SchneewolfMath.BusyBeaver.BB4.Part181Tree009
import SchneewolfMath.BusyBeaver.BB4.Part181Tree010
import SchneewolfMath.BusyBeaver.BB4.Part181Tree011
import SchneewolfMath.BusyBeaver.BB4.Part181Tree012
import SchneewolfMath.BusyBeaver.BB4.Part181Tree013
import SchneewolfMath.BusyBeaver.BB4.Part181Tree014
import SchneewolfMath.BusyBeaver.BB4.Part181Tree016
import SchneewolfMath.BusyBeaver.BB4.Part181Tree017
import SchneewolfMath.BusyBeaver.BB4.Part181Tree018
import SchneewolfMath.BusyBeaver.BB4.Part181Tree019
import SchneewolfMath.BusyBeaver.BB4.Part181Tree020
import SchneewolfMath.BusyBeaver.BB4.Part181Tree021
import SchneewolfMath.BusyBeaver.BB4.Part181Tree022
import SchneewolfMath.BusyBeaver.BB4.Part181Tree026
import SchneewolfMath.BusyBeaver.BB4.Part181Tree028
import SchneewolfMath.BusyBeaver.BB4.Part181Tree029
import SchneewolfMath.BusyBeaver.BB4.Part181Tree031
import SchneewolfMath.BusyBeaver.BB4.Part181Tree033
import SchneewolfMath.BusyBeaver.BB4.Part181Tree034
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part181
noncomputable def p1 : PartialMachine 4 := unpackPartial4 77993073
noncomputable def d1 : SubtreeDB4 := (.node 77993325 ⟨3,3,false,p314,b314⟩ (.node 77993220 ⟨3,3,false,p246,b246⟩ (.node 77993157 ⟨3,3,false,p84,b84⟩ (.node 77993136 ⟨3,3,false,p3,b3⟩ (.node 77993115 ⟨3,3,false,p2,b2⟩ .empty .empty) .empty) (.node 77993178 ⟨3,4,false,p85,b85⟩ .empty .empty)) (.node 77993262 ⟨3,3,false,p248,b248⟩ (.node 77993241 ⟨3,3,false,p247,b247⟩ .empty .empty) (.node 77993283 ⟨3,4,false,p249,b249⟩ .empty .empty))) (.node 77993430 ⟨3,3,false,p686,b686⟩ (.node 77993367 ⟨3,3,false,p476,b476⟩ (.node 77993346 ⟨3,3,false,p395,b395⟩ .empty .empty) (.node 77993388 ⟨3,4,false,p477,b477⟩ .empty .empty)) (.node 77993472 ⟨3,3,false,p688,b688⟩ (.node 77993451 ⟨3,3,false,p687,b687⟩ .empty .empty) (.node 77993493 ⟨3,4,false,p689,b689⟩ .empty .empty))))
theorem b1 : SubtreeBound4 4 3 false p1 :=
  checkPartition4_sound d1 _ _ _ _ (by decide +kernel)
noncomputable def p802 : PartialMachine 4 := unpackPartial4 78187554
noncomputable def d802 : SubtreeDB4 := (.node 78298686 ⟨3,3,false,p1035,b1035⟩ (.node 78252381 ⟨3,3,false,p983,b983⟩ (.node 78224598 ⟨3,3,false,p885,b885⟩ (.node 78215337 ⟨3,3,false,p884,b884⟩ (.node 78206076 ⟨3,3,false,p803,b803⟩ .empty .empty) .empty) (.node 78233859 ⟨3,4,false,p886,b886⟩ .empty .empty)) (.node 78270903 ⟨3,3,false,p985,b985⟩ (.node 78261642 ⟨3,3,false,p984,b984⟩ .empty .empty) (.node 78280164 ⟨3,4,false,p986,b986⟩ .empty .empty))) (.node 78344991 ⟨3,3,false,p1279,b1279⟩ (.node 78317208 ⟨3,3,false,p1117,b1117⟩ (.node 78307947 ⟨3,3,false,p1116,b1116⟩ .empty .empty) (.node 78326469 ⟨3,4,false,p1118,b1118⟩ .empty .empty)) (.node 78363513 ⟨3,3,false,p1281,b1281⟩ (.node 78354252 ⟨3,3,false,p1280,b1280⟩ .empty .empty) (.node 78372774 ⟨3,4,false,p1282,b1282⟩ .empty .empty))))
theorem b802 : SubtreeBound4 4 3 false p802 :=
  checkPartition4_sound d802 _ _ _ _ (by decide +kernel)
noncomputable def p1380 : PartialMachine 4 := unpackPartial4 78576516
noncomputable def d1380 : SubtreeDB4 := (.node 21691639008 ⟨3,4,false,p2077,b2077⟩ (.node 12686196303 ⟨3,4,false,p1849,b1849⟩ (.node 7282930680 ⟨3,4,false,p1783,b1783⟩ (.node 5481842139 ⟨3,4,false,p1574,b1574⟩ (.node 3680753598 ⟨3,4,false,p1381,b1381⟩ .empty .empty) .empty) (.node 9084019221 ⟨3,4,false,p1816,b1816⟩ .empty .empty)) (.node 16288373385 ⟨3,4,false,p1947,b1947⟩ (.node 14487284844 ⟨3,4,false,p1850,b1850⟩ .empty .empty) (.node 18089461926 ⟨3,4,false,p2028,b2028⟩ .empty .empty))) (.node 30697081713 ⟨3,4,false,p2593,b2593⟩ (.node 25293816090 ⟨3,4,false,p2495,b2495⟩ (.node 23492727549 ⟨3,4,false,p2270,b2270⟩ .empty .empty) (.node 27094904631 ⟨3,4,false,p2496,b2496⟩ .empty .empty)) (.node 34299258795 ⟨3,4,false,p2595,b2595⟩ (.node 32498170254 ⟨3,4,false,p2594,b2594⟩ .empty .empty) (.node 36100347336 ⟨3,4,false,p2596,b2596⟩ .empty .empty))))
theorem b1380 : SubtreeBound4 4 4 false p1380 :=
  checkPartition4_sound d1380 _ _ _ _ (by decide +kernel)
noncomputable def p2694 : PartialMachine 4 := unpackPartial4 79159959
noncomputable def d2694 : SubtreeDB4 := (.node 79271091 ⟨3,3,false,p2879,b2879⟩ (.node 79224786 ⟨3,3,false,p2811,b2811⟩ (.node 79197003 ⟨3,3,false,p2697,b2697⟩ (.node 79187742 ⟨3,3,false,p2696,b2696⟩ (.node 79178481 ⟨3,3,false,p2695,b2695⟩ .empty .empty) .empty) (.node 79206264 ⟨3,4,false,p2698,b2698⟩ .empty .empty)) (.node 79243308 ⟨3,3,false,p2813,b2813⟩ (.node 79234047 ⟨3,3,false,p2812,b2812⟩ .empty .empty) (.node 79252569 ⟨3,4,false,p2814,b2814⟩ .empty .empty))) (.node 79317396 ⟨3,3,false,p3155,b3155⟩ (.node 79289613 ⟨3,3,false,p2961,b2961⟩ (.node 79280352 ⟨3,3,false,p2960,b2960⟩ .empty .empty) (.node 79298874 ⟨3,4,false,p2962,b2962⟩ .empty .empty)) (.node 79335918 ⟨3,3,false,p3157,b3157⟩ (.node 79326657 ⟨3,3,false,p3156,b3156⟩ .empty .empty) (.node 79345179 ⟨3,4,false,p3158,b3158⟩ .empty .empty))))
theorem b2694 : SubtreeBound4 4 3 false p2694 :=
  checkPartition4_sound d2694 _ _ _ _ (by decide +kernel)
noncomputable def p3256 : PartialMachine 4 := unpackPartial4 79548921
noncomputable def d3256 : SubtreeDB4 := (.node 1108742373 ⟨3,4,false,p3393,b3393⟩ (.node 679911768 ⟨3,4,false,p3341,b3341⟩ (.node 422613405 ⟨3,4,false,p3259,b3259⟩ (.node 336847284 ⟨3,4,false,p3258,b3258⟩ (.node 251081163 ⟨3,4,false,p3257,b3257⟩ .empty .empty) .empty) (.node 508379526 ⟨3,4,false,p3260,b3260⟩ .empty .empty)) (.node 851444010 ⟨3,4,false,p3391,b3391⟩ (.node 765677889 ⟨3,4,false,p3342,b3342⟩ .empty .empty) (.node 937210131 ⟨3,4,false,p3392,b3392⟩ .empty .empty))) (.node 1537572978 ⟨3,4,false,p3717,b3717⟩ (.node 1280274615 ⟨3,4,false,p3539,b3539⟩ (.node 1194508494 ⟨3,4,false,p3538,b3538⟩ .empty .empty) (.node 1366040736 ⟨3,4,false,p3572,b3572⟩ .empty .empty)) (.node 1709105220 ⟨3,4,false,p3719,b3719⟩ (.node 1623339099 ⟨3,4,false,p3718,b3718⟩ .empty .empty) (.node 1794871341 ⟨3,4,false,p3720,b3720⟩ .empty .empty))))
theorem b3256 : SubtreeBound4 4 4 false p3256 :=
  checkPartition4_sound d3256 _ _ _ _ (by decide +kernel)
noncomputable def p3721 : PartialMachine 4 := unpackPartial4 79937883
noncomputable def d3721 : SubtreeDB4 := (.node 79938135 ⟨3,3,false,p4370,b4370⟩ (.node 79938030 ⟨3,3,false,p4126,b4126⟩ (.node 79937967 ⟨3,3,false,p3804,b3804⟩ (.node 79937946 ⟨3,3,false,p3723,b3723⟩ (.node 79937925 ⟨3,3,false,p3722,b3722⟩ .empty .empty) .empty) (.node 79937988 ⟨3,4,false,p3885,b3885⟩ .empty .empty)) (.node 79938072 ⟨3,3,false,p4208,b4208⟩ (.node 79938051 ⟨3,3,false,p4127,b4127⟩ .empty .empty) (.node 79938093 ⟨3,4,false,p4209,b4209⟩ .empty .empty))) (.node 79938240 ⟨3,3,false,p4758,b4758⟩ (.node 79938177 ⟨3,3,false,p4532,b4532⟩ (.node 79938156 ⟨3,3,false,p4451,b4451⟩ .empty .empty) (.node 79938198 ⟨3,4,false,p4533,b4533⟩ .empty .empty)) (.node 79938282 ⟨3,3,false,p4840,b4840⟩ (.node 79938261 ⟨3,3,false,p4759,b4759⟩ .empty .empty) (.node 79938303 ⟨3,4,false,p4841,b4841⟩ .empty .empty))))
theorem b3721 : SubtreeBound4 4 3 false p3721 :=
  checkPartition4_sound d3721 _ _ _ _ (by decide +kernel)
noncomputable def p5002 : PartialMachine 4 := unpackPartial4 80132364
noncomputable def d5002 : SubtreeDB4 := (.node 80243496 ⟨3,3,false,p5363,b5363⟩ (.node 80197191 ⟨3,3,false,p5183,b5183⟩ (.node 80169408 ⟨3,3,false,p5085,b5085⟩ (.node 80160147 ⟨3,3,false,p5084,b5084⟩ (.node 80150886 ⟨3,3,false,p5003,b5003⟩ .empty .empty) .empty) (.node 80178669 ⟨3,4,false,p5086,b5086⟩ .empty .empty)) (.node 80215713 ⟨3,3,false,p5265,b5265⟩ (.node 80206452 ⟨3,3,false,p5264,b5264⟩ .empty .empty) (.node 80224974 ⟨3,4,false,p5266,b5266⟩ .empty .empty))) (.node 80289801 ⟨3,3,false,p5591,b5591⟩ (.node 80262018 ⟨3,3,false,p5445,b5445⟩ (.node 80252757 ⟨3,3,false,p5444,b5444⟩ .empty .empty) (.node 80271279 ⟨3,4,false,p5446,b5446⟩ .empty .empty)) (.node 80308323 ⟨3,3,false,p5673,b5673⟩ (.node 80299062 ⟨3,3,false,p5672,b5672⟩ .empty .empty) (.node 80317584 ⟨3,4,false,p5674,b5674⟩ .empty .empty))))
theorem b5002 : SubtreeBound4 4 3 false p5002 :=
  checkPartition4_sound d5002 _ _ _ _ (by decide +kernel)
noncomputable def p5820 : PartialMachine 4 := unpackPartial4 80521326
noncomputable def d5820 : SubtreeDB4 := (.node 21693583818 ⟨3,4,false,p6773,b6773⟩ (.node 12688141113 ⟨3,4,false,p6401,b6401⟩ (.node 7284875490 ⟨3,4,false,p6255,b6255⟩ (.node 5483786949 ⟨3,4,false,p6046,b6046⟩ (.node 3682698408 ⟨3,4,false,p5821,b5821⟩ .empty .empty) .empty) (.node 9085964031 ⟨3,4,false,p6352,b6352⟩ .empty .empty)) (.node 16290318195 ⟨3,4,false,p6723,b6723⟩ (.node 14489229654 ⟨3,4,false,p6562,b6562⟩ .empty .empty) (.node 18091406736 ⟨3,4,false,p6724,b6724⟩ .empty .empty))) (.node 30699026523 ⟨3,4,false,p7257,b7257⟩ (.node 25295760900 ⟨3,4,false,p7159,b7159⟩ (.node 23494672359 ⟨3,4,false,p6950,b6950⟩ .empty .empty) (.node 27096849441 ⟨3,4,false,p7160,b7160⟩ .empty .empty)) (.node 34301203605 ⟨3,4,false,p7531,b7531⟩ (.node 32500115064 ⟨3,4,false,p7386,b7386⟩ .empty .empty) (.node 36102292146 ⟨3,4,false,p7532,b7532⟩ .empty .empty))))
theorem b5820 : SubtreeBound4 4 4 false p5820 :=
  checkPartition4_sound d5820 _ _ _ _ (by decide +kernel)
noncomputable def p7616 : PartialMachine 4 := unpackPartial4 81493731
noncomputable def d7616 : SubtreeDB4 := (.node 1110687183 ⟨3,4,false,p8041,b8041⟩ (.node 681856578 ⟨3,4,false,p7941,b7941⟩ (.node 424558215 ⟨3,4,false,p7859,b7859⟩ (.node 338792094 ⟨3,4,false,p7730,b7730⟩ (.node 253025973 ⟨3,4,false,p7617,b7617⟩ .empty .empty) .empty) (.node 510324336 ⟨3,4,false,p7860,b7860⟩ .empty .empty)) (.node 853388820 ⟨3,4,false,p8039,b8039⟩ (.node 767622699 ⟨3,4,false,p7942,b7942⟩ .empty .empty) (.node 939154941 ⟨3,4,false,p8040,b8040⟩ .empty .empty))) (.node 1539517788 ⟨3,4,false,p8573,b8573⟩ (.node 1282219425 ⟨3,4,false,p8427,b8427⟩ (.node 1196453304 ⟨3,4,false,p8218,b8218⟩ .empty .empty) (.node 1367985546 ⟨3,4,false,p8428,b8428⟩ .empty .empty)) (.node 1711050030 ⟨3,4,false,p8575,b8575⟩ (.node 1625283909 ⟨3,4,false,p8574,b8574⟩ .empty .empty) (.node 1796816151 ⟨3,4,false,p8576,b8576⟩ .empty .empty))))
theorem b7616 : SubtreeBound4 4 4 false p7616 :=
  checkPartition4_sound d7616 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part181
