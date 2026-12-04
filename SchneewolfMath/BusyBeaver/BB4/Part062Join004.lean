import SchneewolfMath.BusyBeaver.BB4.Part062Join000
import SchneewolfMath.BusyBeaver.BB4.Part062Join001
import SchneewolfMath.BusyBeaver.BB4.Part062Join002
import SchneewolfMath.BusyBeaver.BB4.Part062Join003
import SchneewolfMath.BusyBeaver.BB4.Part062Tree000
import SchneewolfMath.BusyBeaver.BB4.Part062Tree001
import SchneewolfMath.BusyBeaver.BB4.Part062Tree002
import SchneewolfMath.BusyBeaver.BB4.Part062Tree003
import SchneewolfMath.BusyBeaver.BB4.Part062Tree004
import SchneewolfMath.BusyBeaver.BB4.Part062Tree005
import SchneewolfMath.BusyBeaver.BB4.Part062Tree006
import SchneewolfMath.BusyBeaver.BB4.Part062Tree007
import SchneewolfMath.BusyBeaver.BB4.Part062Tree008
import SchneewolfMath.BusyBeaver.BB4.Part062Tree009
import SchneewolfMath.BusyBeaver.BB4.Part062Tree010
import SchneewolfMath.BusyBeaver.BB4.Part062Tree011
import SchneewolfMath.BusyBeaver.BB4.Part062Tree012
import SchneewolfMath.BusyBeaver.BB4.Part062Tree014
import SchneewolfMath.BusyBeaver.BB4.Part062Tree015
import SchneewolfMath.BusyBeaver.BB4.Part062Tree016
import SchneewolfMath.BusyBeaver.BB4.Part062Tree017
import SchneewolfMath.BusyBeaver.BB4.Part062Tree018
import SchneewolfMath.BusyBeaver.BB4.Part062Tree019
import SchneewolfMath.BusyBeaver.BB4.Part062Tree020
import SchneewolfMath.BusyBeaver.BB4.Part062Tree024
import SchneewolfMath.BusyBeaver.BB4.Part062Tree027
import SchneewolfMath.BusyBeaver.BB4.Part062Tree028
import SchneewolfMath.BusyBeaver.BB4.Part062Tree030
import SchneewolfMath.BusyBeaver.BB4.Part062Tree031
import SchneewolfMath.BusyBeaver.BB4.Part062Tree032
import SchneewolfMath.BusyBeaver.BB4.Part062Tree035
import SchneewolfMath.BusyBeaver.BB4.Part062Tree036
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part062
noncomputable def p2 : PartialMachine 4 := unpackPartial4 3312422
noncomputable def d2 : SubtreeDB4 := (.node 3423554 ⟨3,3,false,p219,b219⟩ (.node 3377249 ⟨3,3,false,p183,b183⟩ (.node 3349466 ⟨3,3,false,p5,b5⟩ (.node 3340205 ⟨3,3,false,p4,b4⟩ (.node 3330944 ⟨3,3,false,p3,b3⟩ .empty .empty) .empty) (.node 3358727 ⟨3,4,false,p86,b86⟩ .empty .empty)) (.node 3395771 ⟨3,3,false,p185,b185⟩ (.node 3386510 ⟨3,3,false,p184,b184⟩ .empty .empty) (.node 3405032 ⟨3,4,false,p186,b186⟩ .empty .empty))) (.node 3469859 ⟨3,3,false,p335,b335⟩ (.node 3442076 ⟨3,3,false,p221,b221⟩ (.node 3432815 ⟨3,3,false,p220,b220⟩ .empty .empty) (.node 3451337 ⟨3,4,false,p222,b222⟩ .empty .empty)) (.node 3488381 ⟨3,3,false,p417,b417⟩ (.node 3479120 ⟨3,3,false,p336,b336⟩ .empty .empty) (.node 3497642 ⟨3,4,false,p418,b418⟩ .empty .empty))))
theorem b2 : SubtreeBound4 4 3 false p2 :=
  checkPartition4_sound d2 _ _ _ _ (by decide +kernel)
noncomputable def p531 : PartialMachine 4 := unpackPartial4 3312443
noncomputable def d531 : SubtreeDB4 := (.node 52321655 ⟨3,3,false,p684,b684⟩ (.node 31901150 ⟨3,3,false,p632,b632⟩ (.node 19648847 ⟨3,3,false,p534,b534⟩ (.node 15564746 ⟨3,3,false,p533,b533⟩ (.node 11480645 ⟨3,3,false,p532,b532⟩ .empty .empty) .empty) (.node 23732948 ⟨3,4,false,p535,b535⟩ .empty .empty)) (.node 40069352 ⟨3,3,false,p634,b634⟩ (.node 35985251 ⟨3,3,false,p633,b633⟩ .empty .empty) (.node 44153453 ⟨3,4,false,p635,b635⟩ .empty .empty))) (.node 72742160 ⟨3,3,false,p912,b912⟩ (.node 60489857 ⟨3,3,false,p766,b766⟩ (.node 56405756 ⟨3,3,false,p765,b765⟩ .empty .empty) (.node 64573958 ⟨3,4,false,p767,b767⟩ .empty .empty)) (.node 80910362 ⟨3,3,false,p994,b994⟩ (.node 76826261 ⟨3,3,false,p913,b913⟩ .empty .empty) (.node 84994463 ⟨3,4,false,p995,b995⟩ .empty .empty))))
theorem b531 : SubtreeBound4 4 3 false p531 :=
  checkPartition4_sound d531 _ _ _ _ (by decide +kernel)
noncomputable def p1124 : PartialMachine 4 := unpackPartial4 3312464
noncomputable def d1124 : SubtreeDB4 := (.node 21616374956 ⟨3,4,false,p1341,b1341⟩ (.node 12610932251 ⟨3,4,false,p1289,b1289⟩ (.node 7207666628 ⟨3,4,false,p1127,b1127⟩ (.node 5406578087 ⟨3,4,false,p1126,b1126⟩ (.node 3605489546 ⟨3,4,false,p1125,b1125⟩ .empty .empty) .empty) (.node 9008755169 ⟨3,4,false,p1240,b1240⟩ .empty .empty)) (.node 16213109333 ⟨3,4,false,p1291,b1291⟩ (.node 14412020792 ⟨3,4,false,p1290,b1290⟩ .empty .empty) (.node 18014197874 ⟨3,4,false,p1292,b1292⟩ .empty .empty))) (.node 30621817661 ⟨3,4,false,p1617,b1617⟩ (.node 25218552038 ⟨3,4,false,p1503,b1503⟩ (.node 23417463497 ⟨3,4,false,p1502,b1502⟩ .empty .empty) (.node 27019640579 ⟨3,4,false,p1504,b1504⟩ .empty .empty)) (.node 34223994743 ⟨3,4,false,p1747,b1747⟩ (.node 32422906202 ⟨3,4,false,p1618,b1618⟩ .empty .empty) (.node 36025083284 ⟨3,4,false,p1748,b1748⟩ .empty .empty))))
theorem b1124 : SubtreeBound4 4 4 false p1124 :=
  checkPartition4_sound d1124 _ _ _ _ (by decide +kernel)
noncomputable def p1864 : PartialMachine 4 := unpackPartial4 3312569
noncomputable def d1864 : SubtreeDB4 := (.node 1032506021 ⟨3,4,false,p2113,b2113⟩ (.node 603675416 ⟨3,4,false,p2109,b2109⟩ (.node 346377053 ⟨3,4,false,p2027,b2027⟩ (.node 260610932 ⟨3,4,false,p1866,b1866⟩ (.node 174844811 ⟨3,4,false,p1865,b1865⟩ .empty .empty) .empty) (.node 432143174 ⟨3,4,false,p2028,b2028⟩ .empty .empty)) (.node 775207658 ⟨3,4,false,p2111,b2111⟩ (.node 689441537 ⟨3,4,false,p2110,b2110⟩ .empty .empty) (.node 860973779 ⟨3,4,false,p2112,b2112⟩ .empty .empty))) (.node 1461336626 ⟨3,4,false,p2597,b2597⟩ (.node 1204038263 ⟨3,4,false,p2451,b2451⟩ (.node 1118272142 ⟨3,4,false,p2226,b2226⟩ .empty .empty) (.node 1289804384 ⟨3,4,false,p2452,b2452⟩ .empty .empty)) (.node 1632868868 ⟨3,4,false,p2807,b2807⟩ (.node 1547102747 ⟨3,4,false,p2598,b2598⟩ .empty .empty) (.node 1718634989 ⟨3,4,false,p2808,b2808⟩ .empty .empty))))
theorem b1864 : SubtreeBound4 4 4 false p1864 :=
  checkPartition4_sound d1864 _ _ _ _ (by decide +kernel)
noncomputable def p2809 : PartialMachine 4 := unpackPartial4 3312611
noncomputable def d2809 : SubtreeDB4 := (.node 3423743 ⟨3,3,false,p3122,b3122⟩ (.node 3377438 ⟨3,3,false,p2878,b2878⟩ (.node 3349655 ⟨3,3,false,p2812,b2812⟩ (.node 3340394 ⟨3,3,false,p2811,b2811⟩ (.node 3331133 ⟨3,3,false,p2810,b2810⟩ .empty .empty) .empty) (.node 3358916 ⟨3,4,false,p2813,b2813⟩ .empty .empty)) (.node 3395960 ⟨3,3,false,p2880,b2880⟩ (.node 3386699 ⟨3,3,false,p2879,b2879⟩ .empty .empty) (.node 3405221 ⟨3,4,false,p2961,b2961⟩ .empty .empty))) (.node 3470048 ⟨3,3,false,p3238,b3238⟩ (.node 3442265 ⟨3,3,false,p3124,b3124⟩ (.node 3433004 ⟨3,3,false,p3123,b3123⟩ .empty .empty) (.node 3451526 ⟨3,4,false,p3125,b3125⟩ .empty .empty)) (.node 3488570 ⟨3,3,false,p3320,b3320⟩ (.node 3479309 ⟨3,3,false,p3239,b3239⟩ .empty .empty) (.node 3497831 ⟨3,4,false,p3401,b3401⟩ .empty .empty))))
theorem b2809 : SubtreeBound4 4 3 false p2809 :=
  checkPartition4_sound d2809 _ _ _ _ (by decide +kernel)
noncomputable def p3610 : PartialMachine 4 := unpackPartial4 3312632
noncomputable def d3610 : SubtreeDB4 := (.node 3423764 ⟨3,3,false,p4003,b4003⟩ (.node 3377459 ⟨3,3,false,p3807,b3807⟩ (.node 3349676 ⟨3,3,false,p3613,b3613⟩ (.node 3340415 ⟨3,3,false,p3612,b3612⟩ (.node 3331154 ⟨3,3,false,p3611,b3611⟩ .empty .empty) .empty) (.node 3358937 ⟨3,4,false,p3694,b3694⟩ .empty .empty)) (.node 3395981 ⟨3,3,false,p3809,b3809⟩ (.node 3386720 ⟨3,3,false,p3808,b3808⟩ .empty .empty) (.node 3405242 ⟨3,4,false,p3890,b3890⟩ .empty .empty))) (.node 3470069 ⟨3,3,false,p4119,b4119⟩ (.node 3442286 ⟨3,3,false,p4005,b4005⟩ (.node 3433025 ⟨3,3,false,p4004,b4004⟩ .empty .empty) (.node 3451547 ⟨3,4,false,p4006,b4006⟩ .empty .empty)) (.node 3488591 ⟨3,3,false,p4201,b4201⟩ (.node 3479330 ⟨3,3,false,p4120,b4120⟩ .empty .empty) (.node 3497852 ⟨3,4,false,p4282,b4282⟩ .empty .empty))))
theorem b3610 : SubtreeBound4 4 3 false p3610 :=
  checkPartition4_sound d3610 _ _ _ _ (by decide +kernel)
noncomputable def p4427 : PartialMachine 4 := unpackPartial4 3312653
noncomputable def d4427 : SubtreeDB4 := (.node 52321865 ⟨3,3,false,p4820,b4820⟩ (.node 31901360 ⟨3,3,false,p4640,b4640⟩ (.node 19649057 ⟨3,3,false,p4430,b4430⟩ (.node 15564956 ⟨3,3,false,p4429,b4429⟩ (.node 11480855 ⟨3,3,false,p4428,b4428⟩ .empty .empty) .empty) (.node 23733158 ⟨3,4,false,p4511,b4511⟩ .empty .empty)) (.node 40069562 ⟨3,3,false,p4722,b4722⟩ (.node 35985461 ⟨3,3,false,p4641,b4641⟩ .empty .empty) (.node 44153663 ⟨3,4,false,p4723,b4723⟩ .empty .empty))) (.node 72742370 ⟨3,3,false,p5032,b5032⟩ (.node 60490067 ⟨3,3,false,p4902,b4902⟩ (.node 56405966 ⟨3,3,false,p4901,b4901⟩ .empty .empty) (.node 64574168 ⟨3,4,false,p4903,b4903⟩ .empty .empty)) (.node 80910572 ⟨3,3,false,p5114,b5114⟩ (.node 76826471 ⟨3,3,false,p5033,b5033⟩ .empty .empty) (.node 84994673 ⟨3,4,false,p5115,b5115⟩ .empty .empty))))
theorem b4427 : SubtreeBound4 4 3 false p4427 :=
  checkPartition4_sound d4427 _ _ _ _ (by decide +kernel)
noncomputable def p5244 : PartialMachine 4 := unpackPartial4 3312674
noncomputable def d5244 : SubtreeDB4 := (.node 21616375166 ⟨3,4,false,p5941,b5941⟩ (.node 12610932461 ⟨3,4,false,p5569,b5569⟩ (.node 7207666838 ⟨3,4,false,p5247,b5247⟩ (.node 5406578297 ⟨3,4,false,p5246,b5246⟩ (.node 3605489756 ⟨3,4,false,p5245,b5245⟩ .empty .empty) .empty) (.node 9008755379 ⟨3,4,false,p5472,b5472⟩ .empty .empty)) (.node 16213109543 ⟨3,4,false,p5779,b5779⟩ (.node 14412021002 ⟨3,4,false,p5682,b5682⟩ .empty .empty) (.node 18014198084 ⟨3,4,false,p5892,b5892⟩ .empty .empty))) (.node 30621817871 ⟨3,4,false,p6201,b6201⟩ (.node 25218552248 ⟨3,4,false,p6087,b6087⟩ (.node 23417463707 ⟨3,4,false,p6086,b6086⟩ .empty .empty) (.node 27019640789 ⟨3,4,false,p6088,b6088⟩ .empty .empty)) (.node 34223994953 ⟨3,4,false,p6347,b6347⟩ (.node 32422906412 ⟨3,4,false,p6202,b6202⟩ .empty .empty) (.node 36025083494 ⟨3,4,false,p6476,b6476⟩ .empty .empty))))
theorem b5244 : SubtreeBound4 4 4 false p5244 :=
  checkPartition4_sound d5244 _ _ _ _ (by decide +kernel)
noncomputable def p6574 : PartialMachine 4 := unpackPartial4 3312737
noncomputable def d6574 : SubtreeDB4 := (.node 52321949 ⟨3,3,false,p7207,b7207⟩ (.node 31901444 ⟨3,3,false,p7011,b7011⟩ (.node 19649141 ⟨3,3,false,p6737,b6737⟩ (.node 15565040 ⟨3,3,false,p6656,b6656⟩ (.node 11480939 ⟨3,3,false,p6575,b6575⟩ .empty .empty) .empty) (.node 23733242 ⟨3,4,false,p6818,b6818⟩ .empty .empty)) (.node 40069646 ⟨3,3,false,p7093,b7093⟩ (.node 35985545 ⟨3,3,false,p7012,b7012⟩ .empty .empty) (.node 44153747 ⟨3,4,false,p7094,b7094⟩ .empty .empty))) (.node 72742454 ⟨3,3,false,p7691,b7691⟩ (.node 60490151 ⟨3,3,false,p7369,b7369⟩ (.node 56406050 ⟨3,3,false,p7288,b7288⟩ .empty .empty) (.node 64574252 ⟨3,4,false,p7450,b7450⟩ .empty .empty)) (.node 80910656 ⟨3,3,false,p7773,b7773⟩ (.node 76826555 ⟨3,3,false,p7692,b7692⟩ .empty .empty) (.node 84994757 ⟨3,4,false,p7774,b7774⟩ .empty .empty))))
theorem b6574 : SubtreeBound4 4 3 false p6574 :=
  checkPartition4_sound d6574 _ _ _ _ (by decide +kernel)
noncomputable def p7920 : PartialMachine 4 := unpackPartial4 3312779
noncomputable def d7920 : SubtreeDB4 := (.node 1032506231 ⟨3,4,false,p8297,b8297⟩ (.node 603675626 ⟨3,4,false,p8293,b8293⟩ (.node 346377263 ⟨3,4,false,p8067,b8067⟩ (.node 260611142 ⟨3,4,false,p7922,b7922⟩ (.node 174845021 ⟨3,4,false,p7921,b7921⟩ .empty .empty) .empty) (.node 432143384 ⟨3,4,false,p8196,b8196⟩ .empty .empty)) (.node 775207868 ⟨3,4,false,p8295,b8295⟩ (.node 689441747 ⟨3,4,false,p8294,b8294⟩ .empty .empty) (.node 860973989 ⟨3,4,false,p8296,b8296⟩ .empty .empty))) (.node 1461336836 ⟨3,4,false,p9005,b9005⟩ (.node 1204038473 ⟨3,4,false,p8651,b8651⟩ (.node 1118272352 ⟨3,4,false,p8442,b8442⟩ .empty .empty) (.node 1289804594 ⟨3,4,false,p8860,b8860⟩ .empty .empty)) (.node 1632869078 ⟨3,4,false,p9215,b9215⟩ (.node 1547102957 ⟨3,4,false,p9006,b9006⟩ .empty .empty) (.node 1718635199 ⟨3,4,false,p9216,b9216⟩ .empty .empty))))
theorem b7920 : SubtreeBound4 4 4 false p7920 :=
  checkPartition4_sound d7920 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part062
