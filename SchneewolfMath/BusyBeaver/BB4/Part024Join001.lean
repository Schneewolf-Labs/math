import SchneewolfMath.BusyBeaver.BB4.Part024Join000
import SchneewolfMath.BusyBeaver.BB4.Part024Tree000
import SchneewolfMath.BusyBeaver.BB4.Part024Tree001
import SchneewolfMath.BusyBeaver.BB4.Part024Tree002
import SchneewolfMath.BusyBeaver.BB4.Part024Tree003
import SchneewolfMath.BusyBeaver.BB4.Part024Tree004
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part024
noncomputable def p9 : PartialMachine 4 := unpackPartial4 1030169834
noncomputable def d9 : SubtreeDB4 := (.node 1030280966 ⟨3,4,false,p18,b18⟩ (.node 1030234661 ⟨3,4,false,p14,b14⟩ (.node 1030206878 ⟨3,4,false,p12,b12⟩ (.node 1030197617 ⟨3,4,false,p11,b11⟩ (.node 1030188356 ⟨3,4,false,p10,b10⟩ .empty .empty) .empty) (.node 1030216139 ⟨3,4,false,p13,b13⟩ .empty .empty)) (.node 1030253183 ⟨3,4,false,p16,b16⟩ (.node 1030243922 ⟨3,4,false,p15,b15⟩ .empty .empty) (.node 1030262444 ⟨3,4,false,p17,b17⟩ .empty .empty))) (.node 1030327271 ⟨3,4,false,p86,b86⟩ (.node 1030299488 ⟨3,4,false,p84,b84⟩ (.node 1030290227 ⟨3,4,false,p19,b19⟩ .empty .empty) (.node 1030308749 ⟨3,4,false,p85,b85⟩ .empty .empty)) (.node 1030345793 ⟨3,4,false,p264,b264⟩ (.node 1030336532 ⟨3,4,false,p87,b87⟩ .empty .empty) (.node 1030355054 ⟨3,4,false,p345,b345⟩ .empty .empty))))
theorem b9 : SubtreeBound4 4 4 false p9 :=
  checkPartition4_sound d9 _ _ _ _ (by decide +kernel)
noncomputable def p490 : PartialMachine 4 := unpackPartial4 1115935955
noncomputable def d490 : SubtreeDB4 := (.node 1164945167 ⟨3,4,false,p499,b499⟩ (.node 1144524662 ⟨3,4,false,p495,b495⟩ (.node 1132272359 ⟨3,4,false,p493,b493⟩ (.node 1128188258 ⟨3,4,false,p492,b492⟩ (.node 1124104157 ⟨3,4,false,p491,b491⟩ .empty .empty) .empty) (.node 1136356460 ⟨3,4,false,p494,b494⟩ .empty .empty)) (.node 1152692864 ⟨3,4,false,p497,b497⟩ (.node 1148608763 ⟨3,4,false,p496,b496⟩ .empty .empty) (.node 1156776965 ⟨3,4,false,p498,b498⟩ .empty .empty))) (.node 1185365672 ⟨3,4,false,p551,b551⟩ (.node 1173113369 ⟨3,4,false,p549,b549⟩ (.node 1169029268 ⟨3,4,false,p548,b548⟩ .empty .empty) (.node 1177197470 ⟨3,4,false,p550,b550⟩ .empty .empty)) (.node 1193533874 ⟨3,4,false,p649,b649⟩ (.node 1189449773 ⟨3,4,false,p552,b552⟩ .empty .empty) (.node 1197617975 ⟨3,4,false,p714,b714⟩ .empty .empty))))
theorem b490 : SubtreeBound4 4 4 false p490 :=
  checkPartition4_sound d490 _ _ _ _ (by decide +kernel)
noncomputable def p831 : PartialMachine 4 := unpackPartial4 1630532681
noncomputable def d831 : SubtreeDB4 := (.node 23243595173 ⟨3,4,false,p840,b840⟩ (.node 14238152468 ⟨3,4,false,p836,b836⟩ (.node 8834886845 ⟨3,4,false,p834,b834⟩ (.node 7033798304 ⟨3,4,false,p833,b833⟩ (.node 5232709763 ⟨3,4,false,p832,b832⟩ .empty .empty) .empty) (.node 10635975386 ⟨3,4,false,p835,b835⟩ .empty .empty)) (.node 17840329550 ⟨3,4,false,p838,b838⟩ (.node 16039241009 ⟨3,4,false,p837,b837⟩ .empty .empty) (.node 19641418091 ⟨3,4,false,p839,b839⟩ .empty .empty))) (.node 32249037878 ⟨3,4,false,p1084,b1084⟩ (.node 26845772255 ⟨3,4,false,p986,b986⟩ (.node 25044683714 ⟨3,4,false,p921,b921⟩ .empty .empty) (.node 28646860796 ⟨3,4,false,p987,b987⟩ .empty .empty)) (.node 35851214960 ⟨3,4,false,p1086,b1086⟩ (.node 34050126419 ⟨3,4,false,p1085,b1085⟩ .empty .empty) (.node 37652303501 ⟨3,4,false,p1087,b1087⟩ .empty .empty))))
theorem b831 : SubtreeBound4 4 4 false p831 :=
  checkPartition4_sound d831 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part024
