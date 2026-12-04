import SchneewolfMath.BusyBeaver.BB4.Part112Join000
import SchneewolfMath.BusyBeaver.BB4.Part112Join001
import SchneewolfMath.BusyBeaver.BB4.Part112Join002
import SchneewolfMath.BusyBeaver.BB4.Part112Tree000
import SchneewolfMath.BusyBeaver.BB4.Part112Tree001
import SchneewolfMath.BusyBeaver.BB4.Part112Tree002
import SchneewolfMath.BusyBeaver.BB4.Part112Tree003
import SchneewolfMath.BusyBeaver.BB4.Part112Tree004
import SchneewolfMath.BusyBeaver.BB4.Part112Tree005
import SchneewolfMath.BusyBeaver.BB4.Part112Tree007
import SchneewolfMath.BusyBeaver.BB4.Part112Tree008
import SchneewolfMath.BusyBeaver.BB4.Part112Tree011
import SchneewolfMath.BusyBeaver.BB4.Part112Tree012
import SchneewolfMath.BusyBeaver.BB4.Part112Tree013
import SchneewolfMath.BusyBeaver.BB4.Part112Tree014
import SchneewolfMath.BusyBeaver.BB4.Part112Tree015
import SchneewolfMath.BusyBeaver.BB4.Part112Tree016
import SchneewolfMath.BusyBeaver.BB4.Part112Tree018
import SchneewolfMath.BusyBeaver.BB4.Part112Tree019
import SchneewolfMath.BusyBeaver.BB4.Part112Tree021
import SchneewolfMath.BusyBeaver.BB4.Part112Tree022
import SchneewolfMath.BusyBeaver.BB4.Part112Tree024
import SchneewolfMath.BusyBeaver.BB4.Part112Tree025
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part112
noncomputable def p2 : PartialMachine 4 := unpackPartial4 277720650
noncomputable def d2 : SubtreeDB4 := (.node 280054422 ⟨3,4,false,p11,b11⟩ (.node 279082017 ⟨3,4,false,p7,b7⟩ (.node 278498574 ⟨3,4,false,p5,b5⟩ (.node 278304093 ⟨3,4,false,p4,b4⟩ (.node 278109612 ⟨3,4,false,p3,b3⟩ .empty .empty) .empty) (.node 278693055 ⟨3,4,false,p6,b6⟩ .empty .empty)) (.node 279470979 ⟨3,4,false,p9,b9⟩ (.node 279276498 ⟨3,4,false,p8,b8⟩ .empty .empty) (.node 279665460 ⟨3,4,false,p10,b10⟩ .empty .empty))) (.node 281026827 ⟨3,4,false,p159,b159⟩ (.node 280443384 ⟨3,4,false,p157,b157⟩ (.node 280248903 ⟨3,4,false,p156,b156⟩ .empty .empty) (.node 280637865 ⟨3,4,false,p158,b158⟩ .empty .empty)) (.node 281415789 ⟨3,4,false,p241,b241⟩ (.node 281221308 ⟨3,4,false,p240,b240⟩ .empty .empty) (.node 281610270 ⟨3,4,false,p242,b242⟩ .empty .empty))))
theorem b2 : SubtreeBound4 4 4 false p2 :=
  checkPartition4_sound d2 _ _ _ _ (by decide +kernel)
noncomputable def p307 : PartialMachine 4 := unpackPartial4 363486771
noncomputable def d307 : SubtreeDB4 := (.node 365820543 ⟨3,4,false,p316,b316⟩ (.node 364848138 ⟨3,4,false,p312,b312⟩ (.node 364264695 ⟨3,4,false,p310,b310⟩ (.node 364070214 ⟨3,4,false,p309,b309⟩ (.node 363875733 ⟨3,4,false,p308,b308⟩ .empty .empty) .empty) (.node 364459176 ⟨3,4,false,p311,b311⟩ .empty .empty)) (.node 365237100 ⟨3,4,false,p314,b314⟩ (.node 365042619 ⟨3,4,false,p313,b313⟩ .empty .empty) (.node 365431581 ⟨3,4,false,p315,b315⟩ .empty .empty))) (.node 366792948 ⟨3,4,false,p496,b496⟩ (.node 366209505 ⟨3,4,false,p494,b494⟩ (.node 366015024 ⟨3,4,false,p493,b493⟩ .empty .empty) (.node 366403986 ⟨3,4,false,p495,b495⟩ .empty .empty)) (.node 367181910 ⟨3,4,false,p578,b578⟩ (.node 366987429 ⟨3,4,false,p577,b577⟩ .empty .empty) (.node 367376391 ⟨3,4,false,p579,b579⟩ .empty .empty))))
theorem b307 : SubtreeBound4 4 4 false p307 :=
  checkPartition4_sound d307 _ _ _ _ (by decide +kernel)
noncomputable def p582 : PartialMachine 4 := unpackPartial4 706551255
noncomputable def d582 : SubtreeDB4 := (.node 708885027 ⟨3,4,false,p591,b591⟩ (.node 707912622 ⟨3,4,false,p587,b587⟩ (.node 707329179 ⟨3,4,false,p585,b585⟩ (.node 707134698 ⟨3,4,false,p584,b584⟩ (.node 706940217 ⟨3,4,false,p583,b583⟩ .empty .empty) .empty) (.node 707523660 ⟨3,4,false,p586,b586⟩ .empty .empty)) (.node 708301584 ⟨3,4,false,p589,b589⟩ (.node 708107103 ⟨3,4,false,p588,b588⟩ .empty .empty) (.node 708496065 ⟨3,4,false,p590,b590⟩ .empty .empty))) (.node 709857432 ⟨3,4,false,p851,b851⟩ (.node 709273989 ⟨3,4,false,p769,b769⟩ (.node 709079508 ⟨3,4,false,p768,b768⟩ .empty .empty) (.node 709468470 ⟨3,4,false,p770,b770⟩ .empty .empty)) (.node 710246394 ⟨3,4,false,p933,b933⟩ (.node 710051913 ⟨3,4,false,p932,b932⟩ .empty .empty) (.node 710440875 ⟨3,4,false,p934,b934⟩ .empty .empty))))
theorem b582 : SubtreeBound4 4 4 false p582 :=
  checkPartition4_sound d582 _ _ _ _ (by decide +kernel)
noncomputable def p935 : PartialMachine 4 := unpackPartial4 792317376
noncomputable def d935 : SubtreeDB4 := (.node 794651148 ⟨3,4,false,p944,b944⟩ (.node 793678743 ⟨3,4,false,p940,b940⟩ (.node 793095300 ⟨3,4,false,p938,b938⟩ (.node 792900819 ⟨3,4,false,p937,b937⟩ (.node 792706338 ⟨3,4,false,p936,b936⟩ .empty .empty) .empty) (.node 793289781 ⟨3,4,false,p939,b939⟩ .empty .empty)) (.node 794067705 ⟨3,4,false,p942,b942⟩ (.node 793873224 ⟨3,4,false,p941,b941⟩ .empty .empty) (.node 794262186 ⟨3,4,false,p943,b943⟩ .empty .empty))) (.node 795623553 ⟨3,4,false,p1092,b1092⟩ (.node 795040110 ⟨3,4,false,p1090,b1090⟩ (.node 794845629 ⟨3,4,false,p1089,b1089⟩ .empty .empty) (.node 795234591 ⟨3,4,false,p1091,b1091⟩ .empty .empty)) (.node 796012515 ⟨3,4,false,p1158,b1158⟩ (.node 795818034 ⟨3,4,false,p1157,b1157⟩ .empty .empty) (.node 796206996 ⟨3,4,false,p1159,b1159⟩ .empty .empty))))
theorem b935 : SubtreeBound4 4 4 false p935 :=
  checkPartition4_sound d935 _ _ _ _ (by decide +kernel)
noncomputable def p1161 : PartialMachine 4 := unpackPartial4 1049615739
noncomputable def d1161 : SubtreeDB4 := (.node 1049726871 ⟨3,4,false,p1922,b1922⟩ (.node 1049680566 ⟨3,4,false,p1518,b1518⟩ (.node 1049652783 ⟨3,4,false,p1372,b1372⟩ (.node 1049643522 ⟨3,4,false,p1323,b1323⟩ (.node 1049634261 ⟨3,4,false,p1162,b1162⟩ .empty .empty) .empty) (.node 1049662044 ⟨3,4,false,p1373,b1373⟩ .empty .empty)) (.node 1049699088 ⟨3,4,false,p1808,b1808⟩ (.node 1049689827 ⟨3,4,false,p1663,b1663⟩ .empty .empty) (.node 1049708349 ⟨3,4,false,p1921,b1921⟩ .empty .empty))) (.node 1049773176 ⟨3,4,false,p2262,b2262⟩ (.node 1049745393 ⟨3,4,false,p2116,b2116⟩ (.node 1049736132 ⟨3,4,false,p2067,b2067⟩ .empty .empty) (.node 1049754654 ⟨3,4,false,p2117,b2117⟩ .empty .empty)) (.node 1049791698 ⟨3,4,false,p2584,b2584⟩ (.node 1049782437 ⟨3,4,false,p2439,b2439⟩ .empty .empty) (.node 1049800959 ⟨3,4,false,p2777,b2777⟩ .empty .empty))))
theorem b1161 : SubtreeBound4 4 4 false p1161 :=
  checkPartition4_sound d1161 _ _ _ _ (by decide +kernel)
noncomputable def p2938 : PartialMachine 4 := unpackPartial4 1135381860
noncomputable def d2938 : SubtreeDB4 := (.node 1137715632 ⟨3,4,false,p3107,b3107⟩ (.node 1136743227 ⟨3,4,false,p2943,b2943⟩ (.node 1136159784 ⟨3,4,false,p2941,b2941⟩ (.node 1135965303 ⟨3,4,false,p2940,b2940⟩ (.node 1135770822 ⟨3,4,false,p2939,b2939⟩ .empty .empty) .empty) (.node 1136354265 ⟨3,4,false,p2942,b2942⟩ .empty .empty)) (.node 1137132189 ⟨3,4,false,p3105,b3105⟩ (.node 1136937708 ⟨3,4,false,p3104,b3104⟩ .empty .empty) (.node 1137326670 ⟨3,4,false,p3106,b3106⟩ .empty .empty))) (.node 1138688037 ⟨3,4,false,p3287,b3287⟩ (.node 1138104594 ⟨3,4,false,p3285,b3285⟩ (.node 1137910113 ⟨3,4,false,p3284,b3284⟩ .empty .empty) (.node 1138299075 ⟨3,4,false,p3286,b3286⟩ .empty .empty)) (.node 1139076999 ⟨3,4,false,p3545,b3545⟩ (.node 1138882518 ⟨3,4,false,p3544,b3544⟩ .empty .empty) (.node 1139271480 ⟨3,4,false,p3658,b3658⟩ .empty .empty))))
theorem b2938 : SubtreeBound4 4 4 false p2938 :=
  checkPartition4_sound d2938 _ _ _ _ (by decide +kernel)
noncomputable def p3803 : PartialMachine 4 := unpackPartial4 1221147981
noncomputable def d3803 : SubtreeDB4 := (.node 1223481753 ⟨3,4,false,p3956,b3956⟩ (.node 1222509348 ⟨3,4,false,p3808,b3808⟩ (.node 1221925905 ⟨3,4,false,p3806,b3806⟩ (.node 1221731424 ⟨3,4,false,p3805,b3805⟩ (.node 1221536943 ⟨3,4,false,p3804,b3804⟩ .empty .empty) .empty) (.node 1222120386 ⟨3,4,false,p3807,b3807⟩ .empty .empty)) (.node 1222898310 ⟨3,4,false,p3922,b3922⟩ (.node 1222703829 ⟨3,4,false,p3873,b3873⟩ .empty .empty) (.node 1223092791 ⟨3,4,false,p3923,b3923⟩ .empty .empty))) (.node 1224454158 ⟨3,4,false,p4152,b4152⟩ (.node 1223870715 ⟨3,4,false,p4150,b4150⟩ (.node 1223676234 ⟨3,4,false,p4149,b4149⟩ .empty .empty) (.node 1224065196 ⟨3,4,false,p4151,b4151⟩ .empty .empty)) (.node 1224843120 ⟨3,4,false,p4522,b4522⟩ (.node 1224648639 ⟨3,4,false,p4361,b4361⟩ .empty .empty) (.node 1225037601 ⟨3,4,false,p4571,b4571⟩ .empty .empty))))
theorem b3803 : SubtreeBound4 4 4 false p3803 :=
  checkPartition4_sound d3803 _ _ _ _ (by decide +kernel)
noncomputable def p4669 : PartialMachine 4 := unpackPartial4 1478446344
noncomputable def d4669 : SubtreeDB4 := (.node 23091508836 ⟨3,4,false,p4886,b4886⟩ (.node 14086066131 ⟨3,4,false,p4786,b4786⟩ (.node 8682800508 ⟨3,4,false,p4736,b4736⟩ (.node 6881711967 ⟨3,4,false,p4671,b4671⟩ (.node 5080623426 ⟨3,4,false,p4670,b4670⟩ .empty .empty) .empty) (.node 10483889049 ⟨3,4,false,p4785,b4785⟩ .empty .empty)) (.node 17688243213 ⟨3,4,false,p4836,b4836⟩ (.node 15887154672 ⟨3,4,false,p4787,b4787⟩ .empty .empty) (.node 19489331754 ⟨3,4,false,p4885,b4885⟩ .empty .empty))) (.node 32096951541 ⟨3,4,false,p5466,b5466⟩ (.node 26693685918 ⟨3,4,false,p5192,b5192⟩ (.node 24892597377 ⟨3,4,false,p5063,b5063⟩ .empty .empty) (.node 28494774459 ⟨3,4,false,p5337,b5337⟩ .empty .empty)) (.node 35699128623 ⟨3,4,false,p5468,b5468⟩ (.node 33898040082 ⟨3,4,false,p5467,b5467⟩ .empty .empty) (.node 37500217164 ⟨3,4,false,p5565,b5565⟩ .empty .empty))))
theorem b4669 : SubtreeBound4 4 4 false p4669 :=
  checkPartition4_sound d4669 _ _ _ _ (by decide +kernel)
noncomputable def p5567 : PartialMachine 4 := unpackPartial4 1649978586
noncomputable def d5567 : SubtreeDB4 := (.node 1652312358 ⟨3,4,false,p5736,b5736⟩ (.node 1651339953 ⟨3,4,false,p5732,b5732⟩ (.node 1650756510 ⟨3,4,false,p5698,b5698⟩ (.node 1650562029 ⟨3,4,false,p5633,b5633⟩ (.node 1650367548 ⟨3,4,false,p5568,b5568⟩ .empty .empty) .empty) (.node 1650950991 ⟨3,4,false,p5699,b5699⟩ .empty .empty)) (.node 1651728915 ⟨3,4,false,p5734,b5734⟩ (.node 1651534434 ⟨3,4,false,p5733,b5733⟩ .empty .empty) (.node 1651923396 ⟨3,4,false,p5735,b5735⟩ .empty .empty))) (.node 1653284763 ⟨3,4,false,p6188,b6188⟩ (.node 1652701320 ⟨3,4,false,p6090,b6090⟩ (.node 1652506839 ⟨3,4,false,p5945,b5945⟩ .empty .empty) (.node 1652895801 ⟨3,4,false,p6091,b6091⟩ .empty .empty)) (.node 1653673725 ⟨3,4,false,p6334,b6334⟩ (.node 1653479244 ⟨3,4,false,p6285,b6285⟩ .empty .empty) (.node 1653868206 ⟨3,4,false,p6335,b6335⟩ .empty .empty))))
theorem b5567 : SubtreeBound4 4 4 false p5567 :=
  checkPartition4_sound d5567 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part112
