import SchneewolfMath.BusyBeaver.BB4.Part105Tree031
import SchneewolfMath.BusyBeaver.BB4.Part105Tree032
import SchneewolfMath.BusyBeaver.BB4.Part105Tree033
import SchneewolfMath.BusyBeaver.BB4.Part105Tree034
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part105
noncomputable def p7980 : PartialMachine 4 := unpackPartial4 27020348730
noncomputable def d7980 : SubtreeDB4 := (.node 28049542182 ⟨2,4,false,p8037,b8037⟩ (.node 27620711577 ⟨2,4,false,p8001,b8001⟩ (.node 27363413214 ⟨2,4,false,p7983,b7983⟩ (.node 27277647093 ⟨2,4,false,p7982,b7982⟩ (.node 27191880972 ⟨2,4,false,p7981,b7981⟩ .empty .empty) .empty) (.node 27449179335 ⟨2,4,false,p8000,b8000⟩ .empty .empty)) (.node 27792243819 ⟨2,4,false,p8019,b8019⟩ (.node 27706477698 ⟨2,4,false,p8018,b8018⟩ .empty .empty) (.node 27878009940 ⟨2,4,false,p8036,b8036⟩ .empty .empty))) (.node 28478372787 ⟨2,4,false,p8057,b8057⟩ (.node 28221074424 ⟨2,4,false,p8055,b8055⟩ (.node 28135308303 ⟨2,4,false,p8054,b8054⟩ .empty .empty) (.node 28306840545 ⟨2,4,false,p8056,b8056⟩ .empty .empty)) (.node 28649905029 ⟨2,4,false,p8091,b8091⟩ (.node 28564138908 ⟨2,4,false,p8074,b8074⟩ .empty .empty) (.node 28735671150 ⟨2,4,false,p8108,b8108⟩ .empty .empty))))
theorem b7980 : SubtreeBound4 3 4 false p7980 :=
  checkPartition4_sound d7980 _ _ _ _ (by decide +kernel)
noncomputable def p8109 : PartialMachine 4 := unpackPartial4 30622525812
noncomputable def d8109 : SubtreeDB4 := (.node 30671535024 ⟨2,4,false,p8182,b8182⟩ (.node 30651114519 ⟨2,4,false,p8146,b8146⟩ (.node 30638862216 ⟨2,4,false,p8128,b8128⟩ (.node 30634778115 ⟨2,4,false,p8127,b8127⟩ (.node 30630694014 ⟨2,4,false,p8110,b8110⟩ .empty .empty) .empty) (.node 30642946317 ⟨2,4,false,p8145,b8145⟩ .empty .empty)) (.node 30659282721 ⟨2,4,false,p8164,b8164⟩ (.node 30655198620 ⟨2,4,false,p8163,b8163⟩ .empty .empty) (.node 30663366822 ⟨2,4,false,p8181,b8181⟩ .empty .empty))) (.node 30691955529 ⟨2,4,false,p8250,b8250⟩ (.node 30679703226 ⟨2,4,false,p8216,b8216⟩ (.node 30675619125 ⟨2,4,false,p8199,b8199⟩ .empty .empty) (.node 30683787327 ⟨2,4,false,p8233,b8233⟩ .empty .empty)) (.node 30700123731 ⟨2,4,false,p8268,b8268⟩ (.node 30696039630 ⟨2,4,false,p8267,b8267⟩ .empty .empty) (.node 30704207832 ⟨2,4,false,p8285,b8285⟩ .empty .empty))))
theorem b8109 : SubtreeBound4 3 4 false p8109 :=
  checkPartition4_sound d8109 _ _ _ _ (by decide +kernel)
noncomputable def p8286 : PartialMachine 4 := unpackPartial4 32423614353
noncomputable def d8286 : SubtreeDB4 := (.node 32472623565 ⟨2,4,false,p8359,b8359⟩ (.node 32452203060 ⟨2,4,false,p8323,b8323⟩ (.node 32439950757 ⟨2,4,false,p8289,b8289⟩ (.node 32435866656 ⟨2,4,false,p8288,b8288⟩ (.node 32431782555 ⟨2,4,false,p8287,b8287⟩ .empty .empty) .empty) (.node 32444034858 ⟨2,4,false,p8306,b8306⟩ .empty .empty)) (.node 32460371262 ⟨2,4,false,p8341,b8341⟩ (.node 32456287161 ⟨2,4,false,p8340,b8340⟩ .empty .empty) (.node 32464455363 ⟨2,4,false,p8358,b8358⟩ .empty .empty))) (.node 32493044070 ⟨2,4,false,p8379,b8379⟩ (.node 32480791767 ⟨2,4,false,p8361,b8361⟩ (.node 32476707666 ⟨2,4,false,p8360,b8360⟩ .empty .empty) (.node 32484875868 ⟨2,4,false,p8362,b8362⟩ .empty .empty)) (.node 32501212272 ⟨2,4,false,p8397,b8397⟩ (.node 32497128171 ⟨2,4,false,p8396,b8396⟩ .empty .empty) (.node 32505296373 ⟨2,4,false,p8414,b8414⟩ .empty .empty))))
theorem b8286 : SubtreeBound4 3 4 false p8286 :=
  checkPartition4_sound d8286 _ _ _ _ (by decide +kernel)
noncomputable def p8415 : PartialMachine 4 := unpackPartial4 34224702894
noncomputable def d8415 : SubtreeDB4 := (.node 35253896346 ⟨2,4,false,p8488,b8488⟩ (.node 34825065741 ⟨2,4,false,p8468,b8468⟩ (.node 34567767378 ⟨2,4,false,p8450,b8450⟩ (.node 34482001257 ⟨2,4,false,p8433,b8433⟩ (.node 34396235136 ⟨2,4,false,p8416,b8416⟩ .empty .empty) .empty) (.node 34653533499 ⟨2,4,false,p8467,b8467⟩ .empty .empty)) (.node 34996597983 ⟨2,4,false,p8486,b8486⟩ (.node 34910831862 ⟨2,4,false,p8469,b8469⟩ .empty .empty) (.node 35082364104 ⟨2,4,false,p8487,b8487⟩ .empty .empty))) (.node 35682726951 ⟨2,4,false,p8556,b8556⟩ (.node 35425428588 ⟨2,4,false,p8522,b8522⟩ (.node 35339662467 ⟨2,4,false,p8505,b8505⟩ .empty .empty) (.node 35511194709 ⟨2,4,false,p8539,b8539⟩ .empty .empty)) (.node 35854259193 ⟨2,4,false,p8590,b8590⟩ (.node 35768493072 ⟨2,4,false,p8573,b8573⟩ .empty .empty) (.node 35940025314 ⟨2,4,false,p8591,b8591⟩ .empty .empty))))
theorem b8415 : SubtreeBound4 3 4 false p8415 :=
  checkPartition4_sound d8415 _ _ _ _ (by decide +kernel)
noncomputable def p8592 : PartialMachine 4 := unpackPartial4 36025791435
noncomputable def d8592 : SubtreeDB4 := (.node 37054984887 ⟨2,4,false,p8665,b8665⟩ (.node 36626154282 ⟨2,4,false,p8645,b8645⟩ (.node 36368855919 ⟨2,4,false,p8627,b8627⟩ (.node 36283089798 ⟨2,4,false,p8610,b8610⟩ (.node 36197323677 ⟨2,4,false,p8593,b8593⟩ .empty .empty) .empty) (.node 36454622040 ⟨2,4,false,p8644,b8644⟩ .empty .empty)) (.node 36797686524 ⟨2,4,false,p8663,b8663⟩ (.node 36711920403 ⟨2,4,false,p8646,b8646⟩ .empty .empty) (.node 36883452645 ⟨2,4,false,p8664,b8664⟩ .empty .empty))) (.node 37483815492 ⟨2,4,false,p8717,b8717⟩ (.node 37226517129 ⟨2,4,false,p8699,b8699⟩ (.node 37140751008 ⟨2,4,false,p8682,b8682⟩ .empty .empty) (.node 37312283250 ⟨2,4,false,p8716,b8716⟩ .empty .empty)) (.node 37655347734 ⟨2,4,false,p8751,b8751⟩ (.node 37569581613 ⟨2,4,false,p8734,b8734⟩ .empty .empty) (.node 37741113855 ⟨2,4,false,p8752,b8752⟩ .empty .empty))))
theorem b8592 : SubtreeBound4 3 4 false p8592 :=
  checkPartition4_sound d8592 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part105
