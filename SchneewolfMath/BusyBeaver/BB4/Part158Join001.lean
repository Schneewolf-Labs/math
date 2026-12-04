import SchneewolfMath.BusyBeaver.BB4.Part158Join000
import SchneewolfMath.BusyBeaver.BB4.Part158Tree000
import SchneewolfMath.BusyBeaver.BB4.Part158Tree001
import SchneewolfMath.BusyBeaver.BB4.Part158Tree002
import SchneewolfMath.BusyBeaver.BB4.Part158Tree003
import SchneewolfMath.BusyBeaver.BB4.Part158Tree004
import SchneewolfMath.BusyBeaver.BB4.Part158Tree005
import SchneewolfMath.BusyBeaver.BB4.Part158Tree006
import SchneewolfMath.BusyBeaver.BB4.Part158Tree007
import SchneewolfMath.BusyBeaver.BB4.Part158Tree008
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part158
noncomputable def p3 : PartialMachine 4 := unpackPartial4 70662
noncomputable def d3 : SubtreeDB4 := (.node 2404434 ⟨3,3,false,p92,b92⟩ (.node 1432029 ⟨3,3,false,p56,b56⟩ (.node 848586 ⟨3,3,false,p6,b6⟩ (.node 654105 ⟨3,3,false,p5,b5⟩ (.node 459624 ⟨3,3,false,p4,b4⟩ .empty .empty) .empty) (.node 1043067 ⟨3,4,false,p7,b7⟩ .empty .empty)) (.node 1820991 ⟨3,3,false,p58,b58⟩ (.node 1626510 ⟨3,3,false,p57,b57⟩ .empty .empty) (.node 2015472 ⟨3,4,false,p59,b59⟩ .empty .empty))) (.node 3376839 ⟨3,3,false,p208,b208⟩ (.node 2793396 ⟨3,3,false,p94,b94⟩ (.node 2598915 ⟨3,3,false,p93,b93⟩ .empty .empty) (.node 2987877 ⟨3,4,false,p95,b95⟩ .empty .empty)) (.node 3765801 ⟨3,3,false,p210,b210⟩ (.node 3571320 ⟨3,3,false,p209,b209⟩ .empty .empty) (.node 3960282 ⟨3,4,false,p211,b211⟩ .empty .empty))))
theorem b3 : SubtreeBound4 4 3 false p3 :=
  checkPartition4_sound d3 _ _ _ _ (by decide +kernel)
noncomputable def p294 : PartialMachine 4 := unpackPartial4 70767
noncomputable def d294 : SubtreeDB4 := (.node 2404539 ⟨3,3,false,p367,b367⟩ (.node 1432134 ⟨3,3,false,p331,b331⟩ (.node 848691 ⟨3,3,false,p297,b297⟩ (.node 654210 ⟨3,3,false,p296,b296⟩ (.node 459729 ⟨3,3,false,p295,b295⟩ .empty .empty) .empty) (.node 1043172 ⟨3,4,false,p298,b298⟩ .empty .empty)) (.node 1821096 ⟨3,3,false,p333,b333⟩ (.node 1626615 ⟨3,3,false,p332,b332⟩ .empty .empty) (.node 2015577 ⟨3,4,false,p334,b334⟩ .empty .empty))) (.node 3376944 ⟨3,3,false,p467,b467⟩ (.node 2793501 ⟨3,3,false,p369,b369⟩ (.node 2599020 ⟨3,3,false,p368,b368⟩ .empty .empty) (.node 2987982 ⟨3,4,false,p370,b370⟩ .empty .empty)) (.node 3765906 ⟨3,3,false,p469,b469⟩ (.node 3571425 ⟨3,3,false,p468,b468⟩ .empty .empty) (.node 3960387 ⟨3,4,false,p470,b470⟩ .empty .empty))))
theorem b294 : SubtreeBound4 4 3 false p294 :=
  checkPartition4_sound d294 _ _ _ _ (by decide +kernel)
noncomputable def p585 : PartialMachine 4 := unpackPartial4 70872
noncomputable def d585 : SubtreeDB4 := (.node 2404644 ⟨3,3,false,p882,b882⟩ (.node 1432239 ⟨3,3,false,p670,b670⟩ (.node 848796 ⟨3,3,false,p588,b588⟩ (.node 654315 ⟨3,3,false,p587,b587⟩ (.node 459834 ⟨3,3,false,p586,b586⟩ .empty .empty) .empty) (.node 1043277 ⟨3,4,false,p589,b589⟩ .empty .empty)) (.node 1821201 ⟨3,3,false,p672,b672⟩ (.node 1626720 ⟨3,3,false,p671,b671⟩ .empty .empty) (.node 2015682 ⟨3,4,false,p753,b753⟩ .empty .empty))) (.node 3377049 ⟨3,3,false,p1014,b1014⟩ (.node 2793606 ⟨3,3,false,p884,b884⟩ (.node 2599125 ⟨3,3,false,p883,b883⟩ .empty .empty) (.node 2988087 ⟨3,4,false,p885,b885⟩ .empty .empty)) (.node 3766011 ⟨3,3,false,p1096,b1096⟩ (.node 3571530 ⟨3,3,false,p1095,b1095⟩ .empty .empty) (.node 3960492 ⟨3,4,false,p1177,b1177⟩ .empty .empty))))
theorem b585 : SubtreeBound4 4 3 false p585 :=
  checkPartition4_sound d585 _ _ _ _ (by decide +kernel)
noncomputable def p1324 : PartialMachine 4 := unpackPartial4 70977
noncomputable def d1324 : SubtreeDB4 := (.node 2404749 ⟨3,3,false,p1717,b1717⟩ (.node 1432344 ⟨3,3,false,p1537,b1537⟩ (.node 848901 ⟨3,3,false,p1327,b1327⟩ (.node 654420 ⟨3,3,false,p1326,b1326⟩ (.node 459939 ⟨3,3,false,p1325,b1325⟩ .empty .empty) .empty) (.node 1043382 ⟨3,4,false,p1408,b1408⟩ .empty .empty)) (.node 1821306 ⟨3,3,false,p1619,b1619⟩ (.node 1626825 ⟨3,3,false,p1538,b1538⟩ .empty .empty) (.node 2015787 ⟨3,4,false,p1620,b1620⟩ .empty .empty))) (.node 3377154 ⟨3,3,false,p2041,b2041⟩ (.node 2793711 ⟨3,3,false,p1799,b1799⟩ (.node 2599230 ⟨3,3,false,p1798,b1798⟩ .empty .empty) (.node 2988192 ⟨3,4,false,p1880,b1880⟩ .empty .empty)) (.node 3766116 ⟨3,3,false,p2043,b2043⟩ (.node 3571635 ⟨3,3,false,p2042,b2042⟩ .empty .empty) (.node 3960597 ⟨3,4,false,p2044,b2044⟩ .empty .empty))))
theorem b1324 : SubtreeBound4 4 3 false p1324 :=
  checkPartition4_sound d1324 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part158
