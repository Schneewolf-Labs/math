import SchneewolfMath.BusyBeaver.BB4.Part144Join000
import SchneewolfMath.BusyBeaver.BB4.Part144Join001
import SchneewolfMath.BusyBeaver.BB4.Part144Tree000
import SchneewolfMath.BusyBeaver.BB4.Part144Tree001
import SchneewolfMath.BusyBeaver.BB4.Part144Tree002
import SchneewolfMath.BusyBeaver.BB4.Part144Tree003
import SchneewolfMath.BusyBeaver.BB4.Part144Tree004
import SchneewolfMath.BusyBeaver.BB4.Part144Tree006
import SchneewolfMath.BusyBeaver.BB4.Part144Tree007
import SchneewolfMath.BusyBeaver.BB4.Part144Tree008
import SchneewolfMath.BusyBeaver.BB4.Part144Tree009
import SchneewolfMath.BusyBeaver.BB4.Part144Tree010
import SchneewolfMath.BusyBeaver.BB4.Part144Tree011
import SchneewolfMath.BusyBeaver.BB4.Part144Tree012
import SchneewolfMath.BusyBeaver.BB4.Part144Tree013
import SchneewolfMath.BusyBeaver.BB4.Part144Tree014
import SchneewolfMath.BusyBeaver.BB4.Part144Tree016
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part144
noncomputable def p3 : PartialMachine 4 := unpackPartial4 42417
noncomputable def d3 : SubtreeDB4 := (.node 49051629 ⟨3,3,false,p444,b444⟩ (.node 28631124 ⟨3,3,false,p216,b216⟩ (.node 16378821 ⟨3,3,false,p6,b6⟩ (.node 12294720 ⟨3,3,false,p5,b5⟩ (.node 8210619 ⟨3,3,false,p4,b4⟩ .empty .empty) .empty) (.node 20462922 ⟨3,4,false,p87,b87⟩ .empty .empty)) (.node 36799326 ⟨3,3,false,p218,b218⟩ (.node 32715225 ⟨3,3,false,p217,b217⟩ .empty .empty) (.node 40883427 ⟨3,4,false,p299,b299⟩ .empty .empty))) (.node 69472134 ⟨3,3,false,p656,b656⟩ (.node 57219831 ⟨3,3,false,p446,b446⟩ (.node 53135730 ⟨3,3,false,p445,b445⟩ .empty .empty) (.node 61303932 ⟨3,4,false,p527,b527⟩ .empty .empty)) (.node 77640336 ⟨3,3,false,p738,b738⟩ (.node 73556235 ⟨3,3,false,p737,b737⟩ .empty .empty) (.node 81724437 ⟨3,4,false,p819,b819⟩ .empty .empty))))
theorem b3 : SubtreeBound4 4 3 false p3 :=
  checkPartition4_sound d3 _ _ _ _ (by decide +kernel)
noncomputable def p1014 : PartialMachine 4 := unpackPartial4 88722
noncomputable def d1014 : SubtreeDB4 := (.node 2422494 ⟨3,3,false,p1535,b1535⟩ (.node 1450089 ⟨3,3,false,p1259,b1259⟩ (.node 866646 ⟨3,3,false,p1017,b1017⟩ (.node 672165 ⟨3,3,false,p1016,b1016⟩ (.node 477684 ⟨3,3,false,p1015,b1015⟩ .empty .empty) .empty) (.node 1061127 ⟨3,4,false,p1098,b1098⟩ .empty .empty)) (.node 1839051 ⟨3,3,false,p1261,b1261⟩ (.node 1644570 ⟨3,3,false,p1260,b1260⟩ .empty .empty) (.node 2033532 ⟨3,4,false,p1342,b1342⟩ .empty .empty))) (.node 3394899 ⟨3,3,false,p1891,b1891⟩ (.node 2811456 ⟨3,3,false,p1617,b1617⟩ (.node 2616975 ⟨3,3,false,p1616,b1616⟩ .empty .empty) (.node 3005937 ⟨3,4,false,p1698,b1698⟩ .empty .empty)) (.node 3783861 ⟨3,3,false,p1893,b1893⟩ (.node 3589380 ⟨3,3,false,p1892,b1892⟩ .empty .empty) (.node 3978342 ⟨3,4,false,p1974,b1974⟩ .empty .empty))))
theorem b1014 : SubtreeBound4 4 3 false p1014 :=
  checkPartition4_sound d1014 _ _ _ _ (by decide +kernel)
noncomputable def p2169 : PartialMachine 4 := unpackPartial4 135027
noncomputable def d2169 : SubtreeDB4 := (.node 49144239 ⟨3,3,false,p2722,b2722⟩ (.node 28723734 ⟨3,3,false,p2382,b2382⟩ (.node 16471431 ⟨3,3,false,p2172,b2172⟩ (.node 12387330 ⟨3,3,false,p2171,b2171⟩ (.node 8303229 ⟨3,3,false,p2170,b2170⟩ .empty .empty) .empty) (.node 20555532 ⟨3,4,false,p2253,b2253⟩ .empty .empty)) (.node 36891936 ⟨3,3,false,p2464,b2464⟩ (.node 32807835 ⟨3,3,false,p2383,b2383⟩ .empty .empty) (.node 40976037 ⟨3,4,false,p2545,b2545⟩ .empty .empty))) (.node 69564744 ⟨3,3,false,p2934,b2934⟩ (.node 57312441 ⟨3,3,false,p2724,b2724⟩ (.node 53228340 ⟨3,3,false,p2723,b2723⟩ .empty .empty) (.node 61396542 ⟨3,4,false,p2805,b2805⟩ .empty .empty)) (.node 77732946 ⟨3,3,false,p3016,b3016⟩ (.node 73648845 ⟨3,3,false,p3015,b3015⟩ .empty .empty) (.node 81817047 ⟨3,4,false,p3097,b3097⟩ .empty .empty))))
theorem b2169 : SubtreeBound4 4 3 false p2169 :=
  checkPartition4_sound d2169 _ _ _ _ (by decide +kernel)
noncomputable def p3292 : PartialMachine 4 := unpackPartial4 181332
noncomputable def d3292 : SubtreeDB4 := (.node 2515104 ⟨3,3,false,p3781,b3781⟩ (.node 1542699 ⟨3,3,false,p3537,b3537⟩ (.node 959256 ⟨3,3,false,p3295,b3295⟩ (.node 764775 ⟨3,3,false,p3294,b3294⟩ (.node 570294 ⟨3,3,false,p3293,b3293⟩ .empty .empty) .empty) (.node 1153737 ⟨3,4,false,p3376,b3376⟩ .empty .empty)) (.node 1931661 ⟨3,3,false,p3539,b3539⟩ (.node 1737180 ⟨3,3,false,p3538,b3538⟩ .empty .empty) (.node 2126142 ⟨3,4,false,p3620,b3620⟩ .empty .empty))) (.node 3487509 ⟨3,3,false,p4137,b4137⟩ (.node 2904066 ⟨3,3,false,p3863,b3863⟩ (.node 2709585 ⟨3,3,false,p3782,b3782⟩ .empty .empty) (.node 3098547 ⟨3,4,false,p3944,b3944⟩ .empty .empty)) (.node 3876471 ⟨3,3,false,p4139,b4139⟩ (.node 3681990 ⟨3,3,false,p4138,b4138⟩ .empty .empty) (.node 4070952 ⟨3,4,false,p4220,b4220⟩ .empty .empty))))
theorem b3292 : SubtreeBound4 4 3 false p3292 :=
  checkPartition4_sound d3292 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part144
