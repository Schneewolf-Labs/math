import SchneewolfMath.BusyBeaver.BB4.Part028Join000
import SchneewolfMath.BusyBeaver.BB4.Part028Tree000
import SchneewolfMath.BusyBeaver.BB4.Part028Tree001
import SchneewolfMath.BusyBeaver.BB4.Part028Tree002
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part028
noncomputable def p9 : PartialMachine 4 := unpackPartial4 1031142239
noncomputable def d9 : SubtreeDB4 := (.node 1031253371 ⟨3,4,false,p18,b18⟩ (.node 1031207066 ⟨3,4,false,p14,b14⟩ (.node 1031179283 ⟨3,4,false,p12,b12⟩ (.node 1031170022 ⟨3,4,false,p11,b11⟩ (.node 1031160761 ⟨3,4,false,p10,b10⟩ .empty .empty) .empty) (.node 1031188544 ⟨3,4,false,p13,b13⟩ .empty .empty)) (.node 1031225588 ⟨3,4,false,p16,b16⟩ (.node 1031216327 ⟨3,4,false,p15,b15⟩ .empty .empty) (.node 1031234849 ⟨3,4,false,p17,b17⟩ .empty .empty))) (.node 1031299676 ⟨3,4,false,p118,b118⟩ (.node 1031271893 ⟨3,4,false,p68,b68⟩ (.node 1031262632 ⟨3,4,false,p19,b19⟩ .empty .empty) (.node 1031281154 ⟨3,4,false,p117,b117⟩ .empty .empty)) (.node 1031318198 ⟨3,4,false,p120,b120⟩ (.node 1031308937 ⟨3,4,false,p119,b119⟩ .empty .empty) (.node 1031327459 ⟨3,4,false,p121,b121⟩ .empty .empty))))
theorem b9 : SubtreeBound4 4 4 false p9 :=
  checkPartition4_sound d9 _ _ _ _ (by decide +kernel)
noncomputable def p314 : PartialMachine 4 := unpackPartial4 1116908360
noncomputable def d314 : SubtreeDB4 := (.node 1165917572 ⟨3,4,false,p323,b323⟩ (.node 1145497067 ⟨3,4,false,p319,b319⟩ (.node 1133244764 ⟨3,4,false,p317,b317⟩ (.node 1129160663 ⟨3,4,false,p316,b316⟩ (.node 1125076562 ⟨3,4,false,p315,b315⟩ .empty .empty) .empty) (.node 1137328865 ⟨3,4,false,p318,b318⟩ .empty .empty)) (.node 1153665269 ⟨3,4,false,p321,b321⟩ (.node 1149581168 ⟨3,4,false,p320,b320⟩ .empty .empty) (.node 1157749370 ⟨3,4,false,p322,b322⟩ .empty .empty))) (.node 1186338077 ⟨3,4,false,p423,b423⟩ (.node 1174085774 ⟨3,4,false,p373,b373⟩ (.node 1170001673 ⟨3,4,false,p372,b372⟩ .empty .empty) (.node 1178169875 ⟨3,4,false,p422,b422⟩ .empty .empty)) (.node 1194506279 ⟨3,4,false,p425,b425⟩ (.node 1190422178 ⟨3,4,false,p424,b424⟩ .empty .empty) (.node 1198590380 ⟨3,4,false,p426,b426⟩ .empty .empty))))
theorem b314 : SubtreeBound4 4 4 false p314 :=
  checkPartition4_sound d314 _ _ _ _ (by decide +kernel)
noncomputable def p587 : PartialMachine 4 := unpackPartial4 1202674481
noncomputable def d587 : SubtreeDB4 := (.node 22815736973 ⟨3,4,false,p596,b596⟩ (.node 13810294268 ⟨3,4,false,p592,b592⟩ (.node 8407028645 ⟨3,4,false,p590,b590⟩ (.node 6605940104 ⟨3,4,false,p589,b589⟩ (.node 4804851563 ⟨3,4,false,p588,b588⟩ .empty .empty) .empty) (.node 10208117186 ⟨3,4,false,p591,b591⟩ .empty .empty)) (.node 17412471350 ⟨3,4,false,p594,b594⟩ (.node 15611382809 ⟨3,4,false,p593,b593⟩ .empty .empty) (.node 19213559891 ⟨3,4,false,p595,b595⟩ .empty .empty))) (.node 31821179678 ⟨3,4,false,p696,b696⟩ (.node 26417914055 ⟨3,4,false,p694,b694⟩ (.node 24616825514 ⟨3,4,false,p645,b645⟩ .empty .empty) (.node 28219002596 ⟨3,4,false,p695,b695⟩ .empty .empty)) (.node 35423356760 ⟨3,4,false,p698,b698⟩ (.node 33622268219 ⟨3,4,false,p697,b697⟩ .empty .empty) (.node 37224445301 ⟨3,4,false,p699,b699⟩ .empty .empty))))
theorem b587 : SubtreeBound4 4 4 false p587 :=
  checkPartition4_sound d587 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part028
