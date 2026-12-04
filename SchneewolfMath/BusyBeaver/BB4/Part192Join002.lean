import SchneewolfMath.BusyBeaver.BB4.Part192Join000
import SchneewolfMath.BusyBeaver.BB4.Part192Join001
import SchneewolfMath.BusyBeaver.BB4.Part192Tree000
import SchneewolfMath.BusyBeaver.BB4.Part192Tree002
import SchneewolfMath.BusyBeaver.BB4.Part192Tree003
import SchneewolfMath.BusyBeaver.BB4.Part192Tree004
import SchneewolfMath.BusyBeaver.BB4.Part192Tree007
import SchneewolfMath.BusyBeaver.BB4.Part192Tree008
import SchneewolfMath.BusyBeaver.BB4.Part192Tree009
import SchneewolfMath.BusyBeaver.BB4.Part192Tree011
import SchneewolfMath.BusyBeaver.BB4.Part192Tree012
import SchneewolfMath.BusyBeaver.BB4.Part192Tree013
import SchneewolfMath.BusyBeaver.BB4.Part192Tree014
import SchneewolfMath.BusyBeaver.BB4.Part192Tree017
import SchneewolfMath.BusyBeaver.BB4.Part192Tree018
import SchneewolfMath.BusyBeaver.BB4.Part192Tree020
import SchneewolfMath.BusyBeaver.BB4.Part192Tree022
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part192
noncomputable def p4 : PartialMachine 4 := unpackPartial4 430783812
noncomputable def d4 : SubtreeDB4 := (.node 22043846304 ⟨3,4,false,p157,b157⟩ (.node 13038403599 ⟨3,4,false,p153,b153⟩ (.node 7635137976 ⟨3,4,false,p103,b103⟩ (.node 5834049435 ⟨3,4,false,p54,b54⟩ (.node 4032960894 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 9436226517 ⟨3,4,false,p152,b152⟩ .empty .empty)) (.node 16640580681 ⟨3,4,false,p155,b155⟩ (.node 14839492140 ⟨3,4,false,p154,b154⟩ .empty .empty) (.node 18441669222 ⟨3,4,false,p156,b156⟩ .empty .empty))) (.node 31049289009 ⟨3,4,false,p657,b657⟩ (.node 25646023386 ⟨3,4,false,p527,b527⟩ (.node 23844934845 ⟨3,4,false,p334,b334⟩ .empty .empty) (.node 27447111927 ⟨3,4,false,p656,b656⟩ .empty .empty)) (.node 34651466091 ⟨3,4,false,p659,b659⟩ (.node 32850377550 ⟨3,4,false,p658,b658⟩ .empty .empty) (.node 36452554632 ⟨3,4,false,p660,b660⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p665 : PartialMachine 4 := unpackPartial4 1031146659
noncomputable def d665 : SubtreeDB4 := (.node 1031257791 ⟨3,4,false,p1010,b1010⟩ (.node 1031211486 ⟨3,4,false,p1006,b1006⟩ (.node 1031183703 ⟨3,4,false,p780,b780⟩ (.node 1031174442 ⟨3,4,false,p779,b779⟩ (.node 1031165181 ⟨3,4,false,p666,b666⟩ .empty .empty) .empty) (.node 1031192964 ⟨3,4,false,p893,b893⟩ .empty .empty)) (.node 1031230008 ⟨3,4,false,p1008,b1008⟩ (.node 1031220747 ⟨3,4,false,p1007,b1007⟩ .empty .empty) (.node 1031239269 ⟨3,4,false,p1009,b1009⟩ .empty .empty))) (.node 1031304096 ⟨3,4,false,p1750,b1750⟩ (.node 1031276313 ⟨3,4,false,p1348,b1348⟩ (.node 1031267052 ⟨3,4,false,p1187,b1187⟩ .empty .empty) (.node 1031285574 ⟨3,4,false,p1557,b1557⟩ .empty .empty)) (.node 1031322618 ⟨3,4,false,p1752,b1752⟩ (.node 1031313357 ⟨3,4,false,p1751,b1751⟩ .empty .empty) (.node 1031331879 ⟨3,4,false,p1753,b1753⟩ .empty .empty))))
theorem b665 : SubtreeBound4 4 4 false p665 :=
  checkPartition4_sound d665 _ _ _ _ (by decide +kernel)
noncomputable def p1946 : PartialMachine 4 := unpackPartial4 1116912780
noncomputable def d1946 : SubtreeDB4 := (.node 1165921992 ⟨3,4,false,p2291,b2291⟩ (.node 1145501487 ⟨3,4,false,p2287,b2287⟩ (.node 1133249184 ⟨3,4,false,p2189,b2189⟩ (.node 1129165083 ⟨3,4,false,p2076,b2076⟩ (.node 1125080982 ⟨3,4,false,p1947,b1947⟩ .empty .empty) .empty) (.node 1137333285 ⟨3,4,false,p2190,b2190⟩ .empty .empty)) (.node 1153669689 ⟨3,4,false,p2289,b2289⟩ (.node 1149585588 ⟨3,4,false,p2288,b2288⟩ .empty .empty) (.node 1157753790 ⟨3,4,false,p2290,b2290⟩ .empty .empty))) (.node 1186342497 ⟨3,4,false,p2935,b2935⟩ (.node 1174090194 ⟨3,4,false,p2645,b2645⟩ (.node 1170006093 ⟨3,4,false,p2484,b2484⟩ .empty .empty) (.node 1178174295 ⟨3,4,false,p2758,b2758⟩ .empty .empty)) (.node 1194510699 ⟨3,4,false,p2937,b2937⟩ (.node 1190426598 ⟨3,4,false,p2936,b2936⟩ .empty .empty) (.node 1198594800 ⟨3,4,false,p2938,b2938⟩ .empty .empty))))
theorem b1946 : SubtreeBound4 4 4 false p1946 :=
  checkPartition4_sound d1946 _ _ _ _ (by decide +kernel)
noncomputable def p3131 : PartialMachine 4 := unpackPartial4 1202678901
noncomputable def d3131 : SubtreeDB4 := (.node 22815741393 ⟨3,4,false,p3284,b3284⟩ (.node 13810298688 ⟨3,4,false,p3280,b3280⟩ (.node 8407033065 ⟨3,4,false,p3134,b3134⟩ (.node 6605944524 ⟨3,4,false,p3133,b3133⟩ (.node 4804855983 ⟨3,4,false,p3132,b3132⟩ .empty .empty) .empty) (.node 10208121606 ⟨3,4,false,p3135,b3135⟩ .empty .empty)) (.node 17412475770 ⟨3,4,false,p3282,b3282⟩ (.node 15611387229 ⟨3,4,false,p3281,b3281⟩ .empty .empty) (.node 19213564311 ⟨3,4,false,p3283,b3283⟩ .empty .empty))) (.node 31821184098 ⟨3,4,false,p3704,b3704⟩ (.node 26417918475 ⟨3,4,false,p3558,b3558⟩ (.node 24616829934 ⟨3,4,false,p3429,b3429⟩ .empty .empty) (.node 28219007016 ⟨3,4,false,p3559,b3559⟩ .empty .empty)) (.node 35423361180 ⟨3,4,false,p3706,b3706⟩ (.node 33622272639 ⟨3,4,false,p3705,b3705⟩ .empty .empty) (.node 37224449721 ⟨3,4,false,p3707,b3707⟩ .empty .empty))))
theorem b3131 : SubtreeBound4 4 4 false p3131 :=
  checkPartition4_sound d3131 _ _ _ _ (by decide +kernel)
noncomputable def p3836 : PartialMachine 4 := unpackPartial4 1288445022
noncomputable def d3836 : SubtreeDB4 := (.node 22901507514 ⟨3,4,false,p4693,b4693⟩ (.node 13896064809 ⟨3,4,false,p4305,b4305⟩ (.node 8492799186 ⟨3,4,false,p4191,b4191⟩ (.node 6691710645 ⟨3,4,false,p4046,b4046⟩ (.node 4890622104 ⟨3,4,false,p3837,b3837⟩ .empty .empty) .empty) (.node 10293887727 ⟨3,4,false,p4304,b4304⟩ .empty .empty)) (.node 17498241891 ⟨3,4,false,p4563,b4563⟩ (.node 15697153350 ⟨3,4,false,p4434,b4434⟩ .empty .empty) (.node 19299330432 ⟨3,4,false,p4692,b4692⟩ .empty .empty))) (.node 31906950219 ⟨3,4,false,p5193,b5193⟩ (.node 26503684596 ⟨3,4,false,p5063,b5063⟩ (.node 24702596055 ⟨3,4,false,p4870,b4870⟩ .empty .empty) (.node 28304773137 ⟨3,4,false,p5192,b5192⟩ .empty .empty)) (.node 35509127301 ⟨3,4,false,p5547,b5547⟩ (.node 33708038760 ⟨3,4,false,p5370,b5370⟩ .empty .empty) (.node 37310215842 ⟨3,4,false,p5692,b5692⟩ .empty .empty))))
theorem b3836 : SubtreeBound4 4 4 false p3836 :=
  checkPartition4_sound d3836 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part192
