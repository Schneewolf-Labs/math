import SchneewolfMath.BusyBeaver.BB4.Part150Join000
import SchneewolfMath.BusyBeaver.BB4.Part150Join001
import SchneewolfMath.BusyBeaver.BB4.Part150Tree000
import SchneewolfMath.BusyBeaver.BB4.Part150Tree001
import SchneewolfMath.BusyBeaver.BB4.Part150Tree002
import SchneewolfMath.BusyBeaver.BB4.Part150Tree003
import SchneewolfMath.BusyBeaver.BB4.Part150Tree004
import SchneewolfMath.BusyBeaver.BB4.Part150Tree006
import SchneewolfMath.BusyBeaver.BB4.Part150Tree007
import SchneewolfMath.BusyBeaver.BB4.Part150Tree008
import SchneewolfMath.BusyBeaver.BB4.Part150Tree009
import SchneewolfMath.BusyBeaver.BB4.Part150Tree011
import SchneewolfMath.BusyBeaver.BB4.Part150Tree012
import SchneewolfMath.BusyBeaver.BB4.Part150Tree013
import SchneewolfMath.BusyBeaver.BB4.Part150Tree014
import SchneewolfMath.BusyBeaver.BB4.Part150Tree016
import SchneewolfMath.BusyBeaver.BB4.Part150Tree017
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part150
noncomputable def p3 : PartialMachine 4 := unpackPartial4 42627
noncomputable def d3 : SubtreeDB4 := (.node 49051839 ⟨3,3,false,p444,b444⟩ (.node 28631334 ⟨3,3,false,p216,b216⟩ (.node 16379031 ⟨3,3,false,p6,b6⟩ (.node 12294930 ⟨3,3,false,p5,b5⟩ (.node 8210829 ⟨3,3,false,p4,b4⟩ .empty .empty) .empty) (.node 20463132 ⟨3,4,false,p87,b87⟩ .empty .empty)) (.node 36799536 ⟨3,3,false,p218,b218⟩ (.node 32715435 ⟨3,3,false,p217,b217⟩ .empty .empty) (.node 40883637 ⟨3,4,false,p299,b299⟩ .empty .empty))) (.node 69472344 ⟨3,3,false,p656,b656⟩ (.node 57220041 ⟨3,3,false,p446,b446⟩ (.node 53135940 ⟨3,3,false,p445,b445⟩ .empty .empty) (.node 61304142 ⟨3,4,false,p527,b527⟩ .empty .empty)) (.node 77640546 ⟨3,3,false,p658,b658⟩ (.node 73556445 ⟨3,3,false,p657,b657⟩ .empty .empty) (.node 81724647 ⟨3,4,false,p739,b739⟩ .empty .empty))))
theorem b3 : SubtreeBound4 4 3 false p3 :=
  checkPartition4_sound d3 _ _ _ _ (by decide +kernel)
noncomputable def p918 : PartialMachine 4 := unpackPartial4 88932
noncomputable def d918 : SubtreeDB4 := (.node 49098144 ⟨3,3,false,p1583,b1583⟩ (.node 28677639 ⟨3,3,false,p1211,b1211⟩ (.node 16425336 ⟨3,3,false,p921,b921⟩ (.node 12341235 ⟨3,3,false,p920,b920⟩ (.node 8257134 ⟨3,3,false,p919,b919⟩ .empty .empty) .empty) (.node 20509437 ⟨3,4,false,p1002,b1002⟩ .empty .empty)) (.node 36845841 ⟨3,3,false,p1293,b1293⟩ (.node 32761740 ⟨3,3,false,p1212,b1212⟩ .empty .empty) (.node 40929942 ⟨3,4,false,p1374,b1374⟩ .empty .empty))) (.node 69518649 ⟨3,3,false,p1923,b1923⟩ (.node 57266346 ⟨3,3,false,p1665,b1665⟩ (.node 53182245 ⟨3,3,false,p1664,b1664⟩ .empty .empty) (.node 61350447 ⟨3,4,false,p1746,b1746⟩ .empty .empty)) (.node 77686851 ⟨3,3,false,p2005,b2005⟩ (.node 73602750 ⟨3,3,false,p1924,b1924⟩ .empty .empty) (.node 81770952 ⟨3,4,false,p2086,b2086⟩ .empty .empty))))
theorem b918 : SubtreeBound4 4 3 false p918 :=
  checkPartition4_sound d918 _ _ _ _ (by decide +kernel)
noncomputable def p2265 : PartialMachine 4 := unpackPartial4 135237
noncomputable def d2265 : SubtreeDB4 := (.node 49144449 ⟨3,3,false,p2818,b2818⟩ (.node 28723944 ⟨3,3,false,p2478,b2478⟩ (.node 16471641 ⟨3,3,false,p2268,b2268⟩ (.node 12387540 ⟨3,3,false,p2267,b2267⟩ (.node 8303439 ⟨3,3,false,p2266,b2266⟩ .empty .empty) .empty) (.node 20555742 ⟨3,4,false,p2349,b2349⟩ .empty .empty)) (.node 36892146 ⟨3,3,false,p2560,b2560⟩ (.node 32808045 ⟨3,3,false,p2479,b2479⟩ .empty .empty) (.node 40976247 ⟨3,4,false,p2641,b2641⟩ .empty .empty))) (.node 69564954 ⟨3,3,false,p3030,b3030⟩ (.node 57312651 ⟨3,3,false,p2820,b2820⟩ (.node 53228550 ⟨3,3,false,p2819,b2819⟩ .empty .empty) (.node 61396752 ⟨3,4,false,p2901,b2901⟩ .empty .empty)) (.node 77733156 ⟨3,3,false,p3112,b3112⟩ (.node 73649055 ⟨3,3,false,p3111,b3111⟩ .empty .empty) (.node 81817257 ⟨3,4,false,p3193,b3193⟩ .empty .empty))))
theorem b2265 : SubtreeBound4 4 3 false p2265 :=
  checkPartition4_sound d2265 _ _ _ _ (by decide +kernel)
noncomputable def p3372 : PartialMachine 4 := unpackPartial4 181542
noncomputable def d3372 : SubtreeDB4 := (.node 49190754 ⟨3,3,false,p4101,b4101⟩ (.node 28770249 ⟨3,3,false,p3745,b3745⟩ (.node 16517946 ⟨3,3,false,p3455,b3455⟩ (.node 12433845 ⟨3,3,false,p3374,b3374⟩ (.node 8349744 ⟨3,3,false,p3373,b3373⟩ .empty .empty) .empty) (.node 20602047 ⟨3,4,false,p3536,b3536⟩ .empty .empty)) (.node 36938451 ⟨3,3,false,p3827,b3827⟩ (.node 32854350 ⟨3,3,false,p3746,b3746⟩ .empty .empty) (.node 41022552 ⟨3,4,false,p3908,b3908⟩ .empty .empty))) (.node 69611259 ⟨3,3,false,p4361,b4361⟩ (.node 57358956 ⟨3,3,false,p4103,b4103⟩ (.node 53274855 ⟨3,3,false,p4102,b4102⟩ .empty .empty) (.node 61443057 ⟨3,4,false,p4184,b4184⟩ .empty .empty)) (.node 77779461 ⟨3,3,false,p4443,b4443⟩ (.node 73695360 ⟨3,3,false,p4362,b4362⟩ .empty .empty) (.node 81863562 ⟨3,4,false,p4524,b4524⟩ .empty .empty))))
theorem b3372 : SubtreeBound4 4 3 false p3372 :=
  checkPartition4_sound d3372 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part150
