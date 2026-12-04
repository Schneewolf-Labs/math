import SchneewolfMath.BusyBeaver.BB4.Part161Join000
import SchneewolfMath.BusyBeaver.BB4.Part161Join001
import SchneewolfMath.BusyBeaver.BB4.Part161Tree000
import SchneewolfMath.BusyBeaver.BB4.Part161Tree001
import SchneewolfMath.BusyBeaver.BB4.Part161Tree002
import SchneewolfMath.BusyBeaver.BB4.Part161Tree004
import SchneewolfMath.BusyBeaver.BB4.Part161Tree005
import SchneewolfMath.BusyBeaver.BB4.Part161Tree006
import SchneewolfMath.BusyBeaver.BB4.Part161Tree007
import SchneewolfMath.BusyBeaver.BB4.Part161Tree008
import SchneewolfMath.BusyBeaver.BB4.Part161Tree009
import SchneewolfMath.BusyBeaver.BB4.Part161Tree010
import SchneewolfMath.BusyBeaver.BB4.Part161Tree012
import SchneewolfMath.BusyBeaver.BB4.Part161Tree013
import SchneewolfMath.BusyBeaver.BB4.Part161Tree014
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part161
noncomputable def p3 : PartialMachine 4 := unpackPartial4 116967
noncomputable def d3 : SubtreeDB4 := (.node 2450739 ⟨3,3,false,p268,b268⟩ (.node 1478334 ⟨3,3,false,p72,b72⟩ (.node 894891 ⟨3,3,false,p6,b6⟩ (.node 700410 ⟨3,3,false,p5,b5⟩ (.node 505929 ⟨3,3,false,p4,b4⟩ .empty .empty) .empty) (.node 1089372 ⟨3,4,false,p7,b7⟩ .empty .empty)) (.node 1867296 ⟨3,3,false,p74,b74⟩ (.node 1672815 ⟨3,3,false,p73,b73⟩ .empty .empty) (.node 2061777 ⟨3,4,false,p155,b155⟩ .empty .empty))) (.node 3423144 ⟨3,3,false,p368,b368⟩ (.node 2839701 ⟨3,3,false,p270,b270⟩ (.node 2645220 ⟨3,3,false,p269,b269⟩ .empty .empty) (.node 3034182 ⟨3,4,false,p271,b271⟩ .empty .empty)) (.node 3812106 ⟨3,3,false,p450,b450⟩ (.node 3617625 ⟨3,3,false,p449,b449⟩ .empty .empty) (.node 4006587 ⟨3,4,false,p531,b531⟩ .empty .empty))))
theorem b3 : SubtreeBound4 4 3 false p3 :=
  checkPartition4_sound d3 _ _ _ _ (by decide +kernel)
noncomputable def p742 : PartialMachine 4 := unpackPartial4 117072
noncomputable def d742 : SubtreeDB4 := (.node 49126284 ⟨3,3,false,p1263,b1263⟩ (.node 28705779 ⟨3,3,false,p939,b939⟩ (.node 16453476 ⟨3,3,false,p745,b745⟩ (.node 12369375 ⟨3,3,false,p744,b744⟩ (.node 8285274 ⟨3,3,false,p743,b743⟩ .empty .empty) .empty) (.node 20537577 ⟨3,4,false,p826,b826⟩ .empty .empty)) (.node 36873981 ⟨3,3,false,p1021,b1021⟩ (.node 32789880 ⟨3,3,false,p1020,b1020⟩ .empty .empty) (.node 40958082 ⟨3,4,false,p1102,b1102⟩ .empty .empty))) (.node 69546789 ⟨3,3,false,p1475,b1475⟩ (.node 57294486 ⟨3,3,false,p1265,b1265⟩ (.node 53210385 ⟨3,3,false,p1264,b1264⟩ .empty .empty) (.node 61378587 ⟨3,4,false,p1346,b1346⟩ .empty .empty)) (.node 77714991 ⟨3,3,false,p1557,b1557⟩ (.node 73630890 ⟨3,3,false,p1556,b1556⟩ .empty .empty) (.node 81799092 ⟨3,4,false,p1638,b1638⟩ .empty .empty))))
theorem b742 : SubtreeBound4 4 3 false p742 :=
  checkPartition4_sound d742 _ _ _ _ (by decide +kernel)
noncomputable def p1833 : PartialMachine 4 := unpackPartial4 117177
noncomputable def d1833 : SubtreeDB4 := (.node 2450949 ⟨3,3,false,p2146,b2146⟩ (.node 1478544 ⟨3,3,false,p1918,b1918⟩ (.node 895101 ⟨3,3,false,p1836,b1836⟩ (.node 700620 ⟨3,3,false,p1835,b1835⟩ (.node 506139 ⟨3,3,false,p1834,b1834⟩ .empty .empty) .empty) (.node 1089582 ⟨3,4,false,p1837,b1837⟩ .empty .empty)) (.node 1867506 ⟨3,3,false,p1920,b1920⟩ (.node 1673025 ⟨3,3,false,p1919,b1919⟩ .empty .empty) (.node 2061987 ⟨3,4,false,p2001,b2001⟩ .empty .empty))) (.node 3423354 ⟨3,3,false,p2246,b2246⟩ (.node 2839911 ⟨3,3,false,p2148,b2148⟩ (.node 2645430 ⟨3,3,false,p2147,b2147⟩ .empty .empty) (.node 3034392 ⟨3,4,false,p2149,b2149⟩ .empty .empty)) (.node 3812316 ⟨3,3,false,p2328,b2328⟩ (.node 3617835 ⟨3,3,false,p2327,b2327⟩ .empty .empty) (.node 4006797 ⟨3,4,false,p2409,b2409⟩ .empty .empty))))
theorem b1833 : SubtreeBound4 4 3 false p1833 :=
  checkPartition4_sound d1833 _ _ _ _ (by decide +kernel)
noncomputable def p2620 : PartialMachine 4 := unpackPartial4 117282
noncomputable def d2620 : SubtreeDB4 := (.node 49126494 ⟨3,3,false,p3253,b3253⟩ (.node 28705989 ⟨3,3,false,p2929,b2929⟩ (.node 16453686 ⟨3,3,false,p2703,b2703⟩ (.node 12369585 ⟨3,3,false,p2702,b2702⟩ (.node 8285484 ⟨3,3,false,p2621,b2621⟩ .empty .empty) .empty) (.node 20537787 ⟨3,4,false,p2784,b2784⟩ .empty .empty)) (.node 36874191 ⟨3,3,false,p3011,b3011⟩ (.node 32790090 ⟨3,3,false,p3010,b3010⟩ .empty .empty) (.node 40958292 ⟨3,4,false,p3092,b3092⟩ .empty .empty))) (.node 69546999 ⟨3,3,false,p3497,b3497⟩ (.node 57294696 ⟨3,3,false,p3255,b3255⟩ (.node 53210595 ⟨3,3,false,p3254,b3254⟩ .empty .empty) (.node 61378797 ⟨3,4,false,p3336,b3336⟩ .empty .empty)) (.node 77715201 ⟨3,3,false,p3579,b3579⟩ (.node 73631100 ⟨3,3,false,p3578,b3578⟩ .empty .empty) (.node 81799302 ⟨3,4,false,p3660,b3660⟩ .empty .empty))))
theorem b2620 : SubtreeBound4 4 3 false p2620 :=
  checkPartition4_sound d2620 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part161
