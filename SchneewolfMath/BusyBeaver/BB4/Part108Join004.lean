import SchneewolfMath.BusyBeaver.BB4.Part108Join003
import SchneewolfMath.BusyBeaver.BB4.Part108Tree001
import SchneewolfMath.BusyBeaver.BB4.Part108Tree005
import SchneewolfMath.BusyBeaver.BB4.Part108Tree021
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part108
noncomputable def p0 : PartialMachine 4 := unpackPartial4 177300
noncomputable def d0 : SubtreeDB4 := (.node 2511072 ⟨4,3,false,p1657,b1657⟩ (.node 1538667 ⟨4,3,false,p1333,b1333⟩ (.node 955224 ⟨4,3,false,p403,b403⟩ (.node 760743 ⟨4,3,false,p402,b402⟩ (.node 566262 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 1149705 ⟨4,4,false,p788,b788⟩ .empty .empty)) (.node 1927629 ⟨4,3,false,p1335,b1335⟩ (.node 1733148 ⟨4,3,false,p1334,b1334⟩ .empty .empty) (.node 2122110 ⟨4,4,false,p1336,b1336⟩ .empty .empty))) (.node 3483477 ⟨4,3,false,p5341,b5341⟩ (.node 2900034 ⟨4,3,false,p3243,b3243⟩ (.node 2705553 ⟨4,3,false,p2634,b2634⟩ .empty .empty) (.node 3094515 ⟨4,4,false,p3980,b3980⟩ .empty .empty)) (.node 3872439 ⟨4,3,false,p5343,b5343⟩ (.node 3677958 ⟨4,3,false,p5342,b5342⟩ .empty .empty) (.node 4066920 ⟨4,4,false,p5344,b5344⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part108
