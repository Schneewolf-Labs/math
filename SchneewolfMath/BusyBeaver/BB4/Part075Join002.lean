import SchneewolfMath.BusyBeaver.BB4.Part075Join000
import SchneewolfMath.BusyBeaver.BB4.Part075Join001
import SchneewolfMath.BusyBeaver.BB4.Part075Tree000
import SchneewolfMath.BusyBeaver.BB4.Part075Tree001
import SchneewolfMath.BusyBeaver.BB4.Part075Tree002
import SchneewolfMath.BusyBeaver.BB4.Part075Tree004
import SchneewolfMath.BusyBeaver.BB4.Part075Tree007
import SchneewolfMath.BusyBeaver.BB4.Part075Tree008
import SchneewolfMath.BusyBeaver.BB4.Part075Tree009
import SchneewolfMath.BusyBeaver.BB4.Part075Tree010
import SchneewolfMath.BusyBeaver.BB4.Part075Tree012
import SchneewolfMath.BusyBeaver.BB4.Part075Tree013
import SchneewolfMath.BusyBeaver.BB4.Part075Tree015
import SchneewolfMath.BusyBeaver.BB4.Part075Tree017
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part075
noncomputable def p4 : PartialMachine 4 := unpackPartial4 430783802
noncomputable def d4 : SubtreeDB4 := (.node 22043846294 ⟨3,4,false,p13,b13⟩ (.node 13038403589 ⟨3,4,false,p9,b9⟩ (.node 7635137966 ⟨3,4,false,p7,b7⟩ (.node 5834049425 ⟨3,4,false,p6,b6⟩ (.node 4032960884 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 9436226507 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 16640580671 ⟨3,4,false,p11,b11⟩ (.node 14839492130 ⟨3,4,false,p10,b10⟩ .empty .empty) (.node 18441669212 ⟨3,4,false,p12,b12⟩ .empty .empty))) (.node 31049288999 ⟨3,4,false,p193,b193⟩ (.node 25646023376 ⟨3,4,false,p191,b191⟩ (.node 23844934835 ⟨3,4,false,p62,b62⟩ .empty .empty) (.node 27447111917 ⟨3,4,false,p192,b192⟩ .empty .empty)) (.node 34651466081 ⟨3,4,false,p195,b195⟩ (.node 32850377540 ⟨3,4,false,p194,b194⟩ .empty .empty) (.node 36452554622 ⟨3,4,false,p196,b196⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p201 : PartialMachine 4 := unpackPartial4 1031146649
noncomputable def d201 : SubtreeDB4 := (.node 1031257781 ⟨3,4,false,p370,b370⟩ (.node 1031211476 ⟨3,4,false,p366,b366⟩ (.node 1031183693 ⟨3,4,false,p204,b204⟩ (.node 1031174432 ⟨3,4,false,p203,b203⟩ (.node 1031165171 ⟨3,4,false,p202,b202⟩ .empty .empty) .empty) (.node 1031192954 ⟨3,4,false,p205,b205⟩ .empty .empty)) (.node 1031229998 ⟨3,4,false,p368,b368⟩ (.node 1031220737 ⟨3,4,false,p367,b367⟩ .empty .empty) (.node 1031239259 ⟨3,4,false,p369,b369⟩ .empty .empty))) (.node 1031304086 ⟨3,4,false,p726,b726⟩ (.node 1031276303 ⟨3,4,false,p484,b484⟩ (.node 1031267042 ⟨3,4,false,p371,b371⟩ .empty .empty) (.node 1031285564 ⟨3,4,false,p565,b565⟩ .empty .empty)) (.node 1031322608 ⟨3,4,false,p728,b728⟩ (.node 1031313347 ⟨3,4,false,p727,b727⟩ .empty .empty) (.node 1031331869 ⟨3,4,false,p729,b729⟩ .empty .empty))))
theorem b201 : SubtreeBound4 4 4 false p201 :=
  checkPartition4_sound d201 _ _ _ _ (by decide +kernel)
noncomputable def p922 : PartialMachine 4 := unpackPartial4 1116912770
noncomputable def d922 : SubtreeDB4 := (.node 1165921982 ⟨3,4,false,p1267,b1267⟩ (.node 1145501477 ⟨3,4,false,p1263,b1263⟩ (.node 1133249174 ⟨3,4,false,p1165,b1165⟩ (.node 1129165073 ⟨3,4,false,p1052,b1052⟩ (.node 1125080972 ⟨3,4,false,p923,b923⟩ .empty .empty) .empty) (.node 1137333275 ⟨3,4,false,p1166,b1166⟩ .empty .empty)) (.node 1153669679 ⟨3,4,false,p1265,b1265⟩ (.node 1149585578 ⟨3,4,false,p1264,b1264⟩ .empty .empty) (.node 1157753780 ⟨3,4,false,p1266,b1266⟩ .empty .empty))) (.node 1186342487 ⟨3,4,false,p1943,b1943⟩ (.node 1174090184 ⟨3,4,false,p1653,b1653⟩ (.node 1170006083 ⟨3,4,false,p1492,b1492⟩ .empty .empty) (.node 1178174285 ⟨3,4,false,p1766,b1766⟩ .empty .empty)) (.node 1194510689 ⟨3,4,false,p1945,b1945⟩ (.node 1190426588 ⟨3,4,false,p1944,b1944⟩ .empty .empty) (.node 1198594790 ⟨3,4,false,p1946,b1946⟩ .empty .empty))))
theorem b922 : SubtreeBound4 4 4 false p922 :=
  checkPartition4_sound d922 _ _ _ _ (by decide +kernel)
noncomputable def p2139 : PartialMachine 4 := unpackPartial4 1202678891
noncomputable def d2139 : SubtreeDB4 := (.node 22815741383 ⟨3,4,false,p2276,b2276⟩ (.node 13810298678 ⟨3,4,false,p2272,b2272⟩ (.node 8407033055 ⟨3,4,false,p2142,b2142⟩ (.node 6605944514 ⟨3,4,false,p2141,b2141⟩ (.node 4804855973 ⟨3,4,false,p2140,b2140⟩ .empty .empty) .empty) (.node 10208121596 ⟨3,4,false,p2143,b2143⟩ .empty .empty)) (.node 17412475760 ⟨3,4,false,p2274,b2274⟩ (.node 15611387219 ⟨3,4,false,p2273,b2273⟩ .empty .empty) (.node 19213564301 ⟨3,4,false,p2275,b2275⟩ .empty .empty))) (.node 31821184088 ⟨3,4,false,p2616,b2616⟩ (.node 26417918465 ⟨3,4,false,p2486,b2486⟩ (.node 24616829924 ⟨3,4,false,p2357,b2357⟩ .empty .empty) (.node 28219007006 ⟨3,4,false,p2487,b2487⟩ .empty .empty)) (.node 35423361170 ⟨3,4,false,p2618,b2618⟩ (.node 33622272629 ⟨3,4,false,p2617,b2617⟩ .empty .empty) (.node 37224449711 ⟨3,4,false,p2619,b2619⟩ .empty .empty))))
theorem b2139 : SubtreeBound4 4 4 false p2139 :=
  checkPartition4_sound d2139 _ _ _ _ (by decide +kernel)
noncomputable def p2748 : PartialMachine 4 := unpackPartial4 1288445012
noncomputable def d2748 : SubtreeDB4 := (.node 22901507504 ⟨3,4,false,p3461,b3461⟩ (.node 13896064799 ⟨3,4,false,p3089,b3089⟩ (.node 8492799176 ⟨3,4,false,p3087,b3087⟩ (.node 6691710635 ⟨3,4,false,p2926,b2926⟩ (.node 4890622094 ⟨3,4,false,p2749,b2749⟩ .empty .empty) .empty) (.node 10293887717 ⟨3,4,false,p3088,b3088⟩ .empty .empty)) (.node 17498241881 ⟨3,4,false,p3331,b3331⟩ (.node 15697153340 ⟨3,4,false,p3218,b3218⟩ .empty .empty) (.node 19299330422 ⟨3,4,false,p3460,b3460⟩ .empty .empty))) (.node 31906950209 ⟨3,4,false,p3817,b3817⟩ (.node 26503684586 ⟨3,4,false,p3815,b3815⟩ (.node 24702596045 ⟨3,4,false,p3622,b3622⟩ .empty .empty) (.node 28304773127 ⟨3,4,false,p3816,b3816⟩ .empty .empty)) (.node 35509127291 ⟨3,4,false,p4171,b4171⟩ (.node 33708038750 ⟨3,4,false,p3994,b3994⟩ .empty .empty) (.node 37310215832 ⟨3,4,false,p4316,b4316⟩ .empty .empty))))
theorem b2748 : SubtreeBound4 4 4 false p2748 :=
  checkPartition4_sound d2748 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part075
