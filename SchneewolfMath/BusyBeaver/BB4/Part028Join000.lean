import SchneewolfMath.BusyBeaver.BB4.Part028Tree000
import SchneewolfMath.BusyBeaver.BB4.Part028Tree001
import SchneewolfMath.BusyBeaver.BB4.Part028Tree002
import SchneewolfMath.BusyBeaver.BB4.Part028Tree003
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part028
noncomputable def p19 : PartialMachine 4 := unpackPartial4 1031262632
noncomputable def d19 : SubtreeDB4 := (.node 1080271844 ⟨2,4,false,p28,b28⟩ (.node 1059851339 ⟨2,4,false,p24,b24⟩ (.node 1047599036 ⟨2,4,false,p22,b22⟩ (.node 1043514935 ⟨2,4,false,p21,b21⟩ (.node 1039430834 ⟨2,4,false,p20,b20⟩ .empty .empty) .empty) (.node 1051683137 ⟨2,4,false,p23,b23⟩ .empty .empty)) (.node 1068019541 ⟨2,4,false,p26,b26⟩ (.node 1063935440 ⟨2,4,false,p25,b25⟩ .empty .empty) (.node 1072103642 ⟨2,4,false,p27,b27⟩ .empty .empty))) (.node 1100692349 ⟨2,4,false,p48,b48⟩ (.node 1088440046 ⟨2,4,false,p30,b30⟩ (.node 1084355945 ⟨2,4,false,p29,b29⟩ .empty .empty) (.node 1092524147 ⟨2,4,false,p47,b47⟩ .empty .empty)) (.node 1108860551 ⟨2,4,false,p50,b50⟩ (.node 1104776450 ⟨2,4,false,p49,b49⟩ .empty .empty) (.node 1112944652 ⟨2,4,false,p51,b51⟩ .empty .empty))))
theorem b19 : SubtreeBound4 3 4 false p19 :=
  checkPartition4_sound d19 _ _ _ _ (by decide +kernel)
noncomputable def p68 : PartialMachine 4 := unpackPartial4 1031271893
noncomputable def d68 : SubtreeDB4 := (.node 22644334385 ⟨2,4,false,p77,b77⟩ (.node 13638891680 ⟨2,4,false,p73,b73⟩ (.node 8235626057 ⟨2,4,false,p71,b71⟩ (.node 6434537516 ⟨2,4,false,p70,b70⟩ (.node 4633448975 ⟨2,4,false,p69,b69⟩ .empty .empty) .empty) (.node 10036714598 ⟨2,4,false,p72,b72⟩ .empty .empty)) (.node 17241068762 ⟨2,4,false,p75,b75⟩ (.node 15439980221 ⟨2,4,false,p74,b74⟩ .empty .empty) (.node 19042157303 ⟨2,4,false,p76,b76⟩ .empty .empty))) (.node 31649777090 ⟨2,4,false,p97,b97⟩ (.node 26246511467 ⟨2,4,false,p95,b95⟩ (.node 24445422926 ⟨2,4,false,p78,b78⟩ .empty .empty) (.node 28047600008 ⟨2,4,false,p96,b96⟩ .empty .empty)) (.node 35251954172 ⟨2,4,false,p99,b99⟩ (.node 33450865631 ⟨2,4,false,p98,b98⟩ .empty .empty) (.node 37053042713 ⟨2,4,false,p100,b100⟩ .empty .empty))))
theorem b68 : SubtreeBound4 3 4 false p68 :=
  checkPartition4_sound d68 _ _ _ _ (by decide +kernel)
noncomputable def p121 : PartialMachine 4 := unpackPartial4 1031327459
noncomputable def d121 : SubtreeDB4 := (.node 1031327711 ⟨2,4,false,p210,b210⟩ (.node 1031327606 ⟨2,4,false,p174,b174⟩ (.node 1031327543 ⟨2,4,false,p156,b156⟩ (.node 1031327522 ⟨2,4,false,p139,b139⟩ (.node 1031327501 ⟨2,4,false,p122,b122⟩ .empty .empty) .empty) (.node 1031327564 ⟨2,4,false,p173,b173⟩ .empty .empty)) (.node 1031327648 ⟨2,4,false,p176,b176⟩ (.node 1031327627 ⟨2,4,false,p175,b175⟩ .empty .empty) (.node 1031327669 ⟨2,4,false,p193,b193⟩ .empty .empty))) (.node 1031327816 ⟨2,4,false,p278,b278⟩ (.node 1031327753 ⟨2,4,false,p244,b244⟩ (.node 1031327732 ⟨2,4,false,p227,b227⟩ .empty .empty) (.node 1031327774 ⟨2,4,false,p261,b261⟩ .empty .empty)) (.node 1031327858 ⟨2,4,false,p280,b280⟩ (.node 1031327837 ⟨2,4,false,p279,b279⟩ .empty .empty) (.node 1031327879 ⟨2,4,false,p297,b297⟩ .empty .empty))))
theorem b121 : SubtreeBound4 3 4 false p121 :=
  checkPartition4_sound d121 _ _ _ _ (by decide +kernel)
noncomputable def p323 : PartialMachine 4 := unpackPartial4 1165917572
noncomputable def d323 : SubtreeDB4 := (.node 1166028704 ⟨2,4,false,p332,b332⟩ (.node 1165982399 ⟨2,4,false,p328,b328⟩ (.node 1165954616 ⟨2,4,false,p326,b326⟩ (.node 1165945355 ⟨2,4,false,p325,b325⟩ (.node 1165936094 ⟨2,4,false,p324,b324⟩ .empty .empty) .empty) (.node 1165963877 ⟨2,4,false,p327,b327⟩ .empty .empty)) (.node 1166000921 ⟨2,4,false,p330,b330⟩ (.node 1165991660 ⟨2,4,false,p329,b329⟩ .empty .empty) (.node 1166010182 ⟨2,4,false,p331,b331⟩ .empty .empty))) (.node 1166075009 ⟨2,4,false,p352,b352⟩ (.node 1166047226 ⟨2,4,false,p334,b334⟩ (.node 1166037965 ⟨2,4,false,p333,b333⟩ .empty .empty) (.node 1166056487 ⟨2,4,false,p351,b351⟩ .empty .empty)) (.node 1166093531 ⟨2,4,false,p354,b354⟩ (.node 1166084270 ⟨2,4,false,p353,b353⟩ .empty .empty) (.node 1166102792 ⟨2,4,false,p355,b355⟩ .empty .empty))))
theorem b323 : SubtreeBound4 3 4 false p323 :=
  checkPartition4_sound d323 _ _ _ _ (by decide +kernel)
noncomputable def p373 : PartialMachine 4 := unpackPartial4 1174085774
noncomputable def d373 : SubtreeDB4 := (.node 22787148266 ⟨2,4,false,p382,b382⟩ (.node 13781705561 ⟨2,4,false,p378,b378⟩ (.node 8378439938 ⟨2,4,false,p376,b376⟩ (.node 6577351397 ⟨2,4,false,p375,b375⟩ (.node 4776262856 ⟨2,4,false,p374,b374⟩ .empty .empty) .empty) (.node 10179528479 ⟨2,4,false,p377,b377⟩ .empty .empty)) (.node 17383882643 ⟨2,4,false,p380,b380⟩ (.node 15582794102 ⟨2,4,false,p379,b379⟩ .empty .empty) (.node 19184971184 ⟨2,4,false,p381,b381⟩ .empty .empty))) (.node 31792590971 ⟨2,4,false,p402,b402⟩ (.node 26389325348 ⟨2,4,false,p400,b400⟩ (.node 24588236807 ⟨2,4,false,p399,b399⟩ .empty .empty) (.node 28190413889 ⟨2,4,false,p401,b401⟩ .empty .empty)) (.node 35394768053 ⟨2,4,false,p404,b404⟩ (.node 33593679512 ⟨2,4,false,p403,b403⟩ .empty .empty) (.node 37195856594 ⟨2,4,false,p405,b405⟩ .empty .empty))))
theorem b373 : SubtreeBound4 3 4 false p373 :=
  checkPartition4_sound d373 _ _ _ _ (by decide +kernel)
noncomputable def p426 : PartialMachine 4 := unpackPartial4 1198590380
noncomputable def d426 : SubtreeDB4 := (.node 1198701512 ⟨2,4,false,p499,b499⟩ (.node 1198655207 ⟨2,4,false,p463,b463⟩ (.node 1198627424 ⟨2,4,false,p445,b445⟩ (.node 1198618163 ⟨2,4,false,p428,b428⟩ (.node 1198608902 ⟨2,4,false,p427,b427⟩ .empty .empty) .empty) (.node 1198636685 ⟨2,4,false,p462,b462⟩ .empty .empty)) (.node 1198673729 ⟨2,4,false,p481,b481⟩ (.node 1198664468 ⟨2,4,false,p480,b480⟩ .empty .empty) (.node 1198682990 ⟨2,4,false,p482,b482⟩ .empty .empty))) (.node 1198747817 ⟨2,4,false,p551,b551⟩ (.node 1198720034 ⟨2,4,false,p517,b517⟩ (.node 1198710773 ⟨2,4,false,p500,b500⟩ .empty .empty) (.node 1198729295 ⟨2,4,false,p534,b534⟩ .empty .empty)) (.node 1198766339 ⟨2,4,false,p569,b569⟩ (.node 1198757078 ⟨2,4,false,p568,b568⟩ .empty .empty) (.node 1198775600 ⟨2,4,false,p570,b570⟩ .empty .empty))))
theorem b426 : SubtreeBound4 3 4 false p426 :=
  checkPartition4_sound d426 _ _ _ _ (by decide +kernel)
noncomputable def p596 : PartialMachine 4 := unpackPartial4 22815736973
noncomputable def d596 : SubtreeDB4 := (.node 22815848105 ⟨2,4,false,p605,b605⟩ (.node 22815801800 ⟨2,4,false,p601,b601⟩ (.node 22815774017 ⟨2,4,false,p599,b599⟩ (.node 22815764756 ⟨2,4,false,p598,b598⟩ (.node 22815755495 ⟨2,4,false,p597,b597⟩ .empty .empty) .empty) (.node 22815783278 ⟨2,4,false,p600,b600⟩ .empty .empty)) (.node 22815820322 ⟨2,4,false,p603,b603⟩ (.node 22815811061 ⟨2,4,false,p602,b602⟩ .empty .empty) (.node 22815829583 ⟨2,4,false,p604,b604⟩ .empty .empty))) (.node 22815894410 ⟨2,4,false,p625,b625⟩ (.node 22815866627 ⟨2,4,false,p623,b623⟩ (.node 22815857366 ⟨2,4,false,p606,b606⟩ .empty .empty) (.node 22815875888 ⟨2,4,false,p624,b624⟩ .empty .empty)) (.node 22815912932 ⟨2,4,false,p627,b627⟩ (.node 22815903671 ⟨2,4,false,p626,b626⟩ .empty .empty) (.node 22815922193 ⟨2,4,false,p628,b628⟩ .empty .empty))))
theorem b596 : SubtreeBound4 3 4 false p596 :=
  checkPartition4_sound d596 _ _ _ _ (by decide +kernel)
noncomputable def p645 : PartialMachine 4 := unpackPartial4 24616825514
noncomputable def d645 : SubtreeDB4 := (.node 24665834726 ⟨2,4,false,p654,b654⟩ (.node 24645414221 ⟨2,4,false,p650,b650⟩ (.node 24633161918 ⟨2,4,false,p648,b648⟩ (.node 24629077817 ⟨2,4,false,p647,b647⟩ (.node 24624993716 ⟨2,4,false,p646,b646⟩ .empty .empty) .empty) (.node 24637246019 ⟨2,4,false,p649,b649⟩ .empty .empty)) (.node 24653582423 ⟨2,4,false,p652,b652⟩ (.node 24649498322 ⟨2,4,false,p651,b651⟩ .empty .empty) (.node 24657666524 ⟨2,4,false,p653,b653⟩ .empty .empty))) (.node 24686255231 ⟨2,4,false,p674,b674⟩ (.node 24674002928 ⟨2,4,false,p672,b672⟩ (.node 24669918827 ⟨2,4,false,p671,b671⟩ .empty .empty) (.node 24678087029 ⟨2,4,false,p673,b673⟩ .empty .empty)) (.node 24694423433 ⟨2,4,false,p676,b676⟩ (.node 24690339332 ⟨2,4,false,p675,b675⟩ .empty .empty) (.node 24698507534 ⟨2,4,false,p677,b677⟩ .empty .empty))))
theorem b645 : SubtreeBound4 3 4 false p645 :=
  checkPartition4_sound d645 _ _ _ _ (by decide +kernel)
noncomputable def p699 : PartialMachine 4 := unpackPartial4 37224445301
noncomputable def d699 : SubtreeDB4 := (.node 37273454513 ⟨2,4,false,p740,b740⟩ (.node 37253034008 ⟨2,4,false,p704,b704⟩ (.node 37240781705 ⟨2,4,false,p702,b702⟩ (.node 37236697604 ⟨2,4,false,p701,b701⟩ (.node 37232613503 ⟨2,4,false,p700,b700⟩ .empty .empty) .empty) (.node 37244865806 ⟨2,4,false,p703,b703⟩ .empty .empty)) (.node 37261202210 ⟨2,4,false,p738,b738⟩ (.node 37257118109 ⟨2,4,false,p721,b721⟩ .empty .empty) (.node 37265286311 ⟨2,4,false,p739,b739⟩ .empty .empty))) (.node 37293875018 ⟨2,4,false,p760,b760⟩ (.node 37281622715 ⟨2,4,false,p758,b758⟩ (.node 37277538614 ⟨2,4,false,p757,b757⟩ .empty .empty) (.node 37285706816 ⟨2,4,false,p759,b759⟩ .empty .empty)) (.node 37302043220 ⟨2,4,false,p794,b794⟩ (.node 37297959119 ⟨2,4,false,p777,b777⟩ .empty .empty) (.node 37306127321 ⟨2,4,false,p795,b795⟩ .empty .empty))))
theorem b699 : SubtreeBound4 3 4 false p699 :=
  checkPartition4_sound d699 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part028
