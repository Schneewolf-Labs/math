import SchneewolfMath.BusyBeaver.BB4.Part091Join000
import SchneewolfMath.BusyBeaver.BB4.Part091Join001
import SchneewolfMath.BusyBeaver.BB4.Part091Tree000
import SchneewolfMath.BusyBeaver.BB4.Part091Tree001
import SchneewolfMath.BusyBeaver.BB4.Part091Tree002
import SchneewolfMath.BusyBeaver.BB4.Part091Tree003
import SchneewolfMath.BusyBeaver.BB4.Part091Tree004
import SchneewolfMath.BusyBeaver.BB4.Part091Tree006
import SchneewolfMath.BusyBeaver.BB4.Part091Tree007
import SchneewolfMath.BusyBeaver.BB4.Part091Tree008
import SchneewolfMath.BusyBeaver.BB4.Part091Tree009
import SchneewolfMath.BusyBeaver.BB4.Part091Tree011
import SchneewolfMath.BusyBeaver.BB4.Part091Tree012
import SchneewolfMath.BusyBeaver.BB4.Part091Tree015
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part091
noncomputable def p3 : PartialMachine 4 := unpackPartial4 38196
noncomputable def d3 : SubtreeDB4 := (.node 49047408 ⟨3,3,false,p332,b332⟩ (.node 28626903 ⟨3,3,false,p168,b168⟩ (.node 16374600 ⟨3,3,false,p6,b6⟩ (.node 12290499 ⟨3,3,false,p5,b5⟩ (.node 8206398 ⟨3,3,false,p4,b4⟩ .empty .empty) .empty) (.node 20458701 ⟨3,4,false,p87,b87⟩ .empty .empty)) (.node 36795105 ⟨3,3,false,p170,b170⟩ (.node 32711004 ⟨3,3,false,p169,b169⟩ .empty .empty) (.node 40879206 ⟨3,4,false,p251,b251⟩ .empty .empty))) (.node 69467913 ⟨3,3,false,p528,b528⟩ (.node 57215610 ⟨3,3,false,p334,b334⟩ (.node 53131509 ⟨3,3,false,p333,b333⟩ .empty .empty) (.node 61299711 ⟨3,4,false,p415,b415⟩ .empty .empty)) (.node 77636115 ⟨3,3,false,p530,b530⟩ (.node 73552014 ⟨3,3,false,p529,b529⟩ .empty .empty) (.node 81720216 ⟨3,4,false,p611,b611⟩ .empty .empty))))
theorem b3 : SubtreeBound4 4 3 false p3 :=
  checkPartition4_sound d3 _ _ _ _ (by decide +kernel)
noncomputable def p758 : PartialMachine 4 := unpackPartial4 84501
noncomputable def d758 : SubtreeDB4 := (.node 2418273 ⟨3,3,false,p1215,b1215⟩ (.node 1445868 ⟨3,3,false,p1099,b1099⟩ (.node 862425 ⟨3,3,false,p841,b841⟩ (.node 667944 ⟨3,3,false,p840,b840⟩ (.node 473463 ⟨3,3,false,p759,b759⟩ .empty .empty) .empty) (.node 1056906 ⟨3,4,false,p922,b922⟩ .empty .empty)) (.node 1834830 ⟨3,3,false,p1101,b1101⟩ (.node 1640349 ⟨3,3,false,p1100,b1100⟩ .empty .empty) (.node 2029311 ⟨3,4,false,p1102,b1102⟩ .empty .empty))) (.node 3390678 ⟨3,3,false,p1491,b1491⟩ (.node 2807235 ⟨3,3,false,p1217,b1217⟩ (.node 2612754 ⟨3,3,false,p1216,b1216⟩ .empty .empty) (.node 3001716 ⟨3,4,false,p1298,b1298⟩ .empty .empty)) (.node 3779640 ⟨3,3,false,p1573,b1573⟩ (.node 3585159 ⟨3,3,false,p1572,b1572⟩ .empty .empty) (.node 3974121 ⟨3,4,false,p1574,b1574⟩ .empty .empty))))
theorem b758 : SubtreeBound4 4 3 false p758 :=
  checkPartition4_sound d758 _ _ _ _ (by decide +kernel)
noncomputable def p1737 : PartialMachine 4 := unpackPartial4 130806
noncomputable def d1737 : SubtreeDB4 := (.node 49140018 ⟨3,3,false,p2258,b2258⟩ (.node 28719513 ⟨3,3,false,p1950,b1950⟩ (.node 16467210 ⟨3,3,false,p1740,b1740⟩ (.node 12383109 ⟨3,3,false,p1739,b1739⟩ (.node 8299008 ⟨3,3,false,p1738,b1738⟩ .empty .empty) .empty) (.node 20551311 ⟨3,4,false,p1821,b1821⟩ .empty .empty)) (.node 36887715 ⟨3,3,false,p2032,b2032⟩ (.node 32803614 ⟨3,3,false,p1951,b1951⟩ .empty .empty) (.node 40971816 ⟨3,4,false,p2113,b2113⟩ .empty .empty))) (.node 69560523 ⟨3,3,false,p2454,b2454⟩ (.node 57308220 ⟨3,3,false,p2260,b2260⟩ (.node 53224119 ⟨3,3,false,p2259,b2259⟩ .empty .empty) (.node 61392321 ⟨3,4,false,p2341,b2341⟩ .empty .empty)) (.node 77728725 ⟨3,3,false,p2456,b2456⟩ (.node 73644624 ⟨3,3,false,p2455,b2455⟩ .empty .empty) (.node 81812826 ⟨3,4,false,p2537,b2537⟩ .empty .empty))))
theorem b1737 : SubtreeBound4 4 3 false p1737 :=
  checkPartition4_sound d1737 _ _ _ _ (by decide +kernel)
noncomputable def p2716 : PartialMachine 4 := unpackPartial4 177111
noncomputable def d2716 : SubtreeDB4 := (.node 2510883 ⟨3,3,false,p3301,b3301⟩ (.node 1538478 ⟨3,3,false,p3089,b3089⟩ (.node 955035 ⟨3,3,false,p2799,b2799⟩ (.node 760554 ⟨3,3,false,p2798,b2798⟩ (.node 566073 ⟨3,3,false,p2717,b2717⟩ .empty .empty) .empty) (.node 1149516 ⟨3,4,false,p2880,b2880⟩ .empty .empty)) (.node 1927440 ⟨3,3,false,p3171,b3171⟩ (.node 1732959 ⟨3,3,false,p3090,b3090⟩ .empty .empty) (.node 2121921 ⟨3,4,false,p3172,b3172⟩ .empty .empty))) (.node 3483288 ⟨3,3,false,p3737,b3737⟩ (.node 2899845 ⟨3,3,false,p3463,b3463⟩ (.node 2705364 ⟨3,3,false,p3382,b3382⟩ .empty .empty) (.node 3094326 ⟨3,4,false,p3544,b3544⟩ .empty .empty)) (.node 3872250 ⟨3,3,false,p3899,b3899⟩ (.node 3677769 ⟨3,3,false,p3818,b3818⟩ .empty .empty) (.node 4066731 ⟨3,4,false,p3900,b3900⟩ .empty .empty))))
theorem b2716 : SubtreeBound4 4 3 false p2716 :=
  checkPartition4_sound d2716 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part091
