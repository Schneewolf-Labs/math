import SchneewolfMath.BusyBeaver.BB4.Part171Join000
import SchneewolfMath.BusyBeaver.BB4.Part171Join001
import SchneewolfMath.BusyBeaver.BB4.Part171Join002
import SchneewolfMath.BusyBeaver.BB4.Part171Join003
import SchneewolfMath.BusyBeaver.BB4.Part171Tree000
import SchneewolfMath.BusyBeaver.BB4.Part171Tree001
import SchneewolfMath.BusyBeaver.BB4.Part171Tree002
import SchneewolfMath.BusyBeaver.BB4.Part171Tree003
import SchneewolfMath.BusyBeaver.BB4.Part171Tree004
import SchneewolfMath.BusyBeaver.BB4.Part171Tree005
import SchneewolfMath.BusyBeaver.BB4.Part171Tree006
import SchneewolfMath.BusyBeaver.BB4.Part171Tree008
import SchneewolfMath.BusyBeaver.BB4.Part171Tree009
import SchneewolfMath.BusyBeaver.BB4.Part171Tree010
import SchneewolfMath.BusyBeaver.BB4.Part171Tree011
import SchneewolfMath.BusyBeaver.BB4.Part171Tree012
import SchneewolfMath.BusyBeaver.BB4.Part171Tree013
import SchneewolfMath.BusyBeaver.BB4.Part171Tree014
import SchneewolfMath.BusyBeaver.BB4.Part171Tree015
import SchneewolfMath.BusyBeaver.BB4.Part171Tree017
import SchneewolfMath.BusyBeaver.BB4.Part171Tree018
import SchneewolfMath.BusyBeaver.BB4.Part171Tree020
import SchneewolfMath.BusyBeaver.BB4.Part171Tree021
import SchneewolfMath.BusyBeaver.BB4.Part171Tree022
import SchneewolfMath.BusyBeaver.BB4.Part171Tree023
import SchneewolfMath.BusyBeaver.BB4.Part171Tree024
import SchneewolfMath.BusyBeaver.BB4.Part171Tree025
import SchneewolfMath.BusyBeaver.BB4.Part171Tree026
import SchneewolfMath.BusyBeaver.BB4.Part171Tree027
import SchneewolfMath.BusyBeaver.BB4.Part171Tree028
import SchneewolfMath.BusyBeaver.BB4.Part171Tree029
import SchneewolfMath.BusyBeaver.BB4.Part171Tree030
import SchneewolfMath.BusyBeaver.BB4.Part171Tree032
import SchneewolfMath.BusyBeaver.BB4.Part171Tree033
import SchneewolfMath.BusyBeaver.BB4.Part171Tree034
import SchneewolfMath.BusyBeaver.BB4.Part171Tree035
import SchneewolfMath.BusyBeaver.BB4.Part171Tree036
import SchneewolfMath.BusyBeaver.BB4.Part171Tree037
import SchneewolfMath.BusyBeaver.BB4.Part171Tree038
import SchneewolfMath.BusyBeaver.BB4.Part171Tree039
import SchneewolfMath.BusyBeaver.BB4.Part171Tree040
import SchneewolfMath.BusyBeaver.BB4.Part171Tree041
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part171
noncomputable def p2 : PartialMachine 4 := unpackPartial4 28594962
noncomputable def d2 : SubtreeDB4 := (.node 30928734 ⟨3,3,false,p347,b347⟩ (.node 29956329 ⟨3,3,false,p119,b119⟩ (.node 29372886 ⟨3,3,false,p5,b5⟩ (.node 29178405 ⟨3,3,false,p4,b4⟩ (.node 28983924 ⟨3,3,false,p3,b3⟩ .empty .empty) .empty) (.node 29567367 ⟨3,4,false,p6,b6⟩ .empty .empty)) (.node 30345291 ⟨3,3,false,p201,b201⟩ (.node 30150810 ⟨3,3,false,p120,b120⟩ .empty .empty) (.node 30539772 ⟨3,4,false,p202,b202⟩ .empty .empty))) (.node 31901139 ⟨3,3,false,p543,b543⟩ (.node 31317696 ⟨3,3,false,p429,b429⟩ (.node 31123215 ⟨3,3,false,p428,b428⟩ .empty .empty) (.node 31512177 ⟨3,4,false,p430,b430⟩ .empty .empty)) (.node 32290101 ⟨3,3,false,p705,b705⟩ (.node 32095620 ⟨3,3,false,p624,b624⟩ .empty .empty) (.node 32484582 ⟨3,4,false,p706,b706⟩ .empty .empty))))
theorem b2 : SubtreeBound4 4 3 false p2 :=
  checkPartition4_sound d2 _ _ _ _ (by decide +kernel)
noncomputable def p851 : PartialMachine 4 := unpackPartial4 28594983
noncomputable def d851 : SubtreeDB4 := (.node 30928755 ⟨3,3,false,p1100,b1100⟩ (.node 29956350 ⟨3,3,false,p920,b920⟩ (.node 29372907 ⟨3,3,false,p854,b854⟩ (.node 29178426 ⟨3,3,false,p853,b853⟩ (.node 28983945 ⟨3,3,false,p852,b852⟩ .empty .empty) .empty) (.node 29567388 ⟨3,4,false,p855,b855⟩ .empty .empty)) (.node 30345312 ⟨3,3,false,p1002,b1002⟩ (.node 30150831 ⟨3,3,false,p921,b921⟩ .empty .empty) (.node 30539793 ⟨3,4,false,p1003,b1003⟩ .empty .empty))) (.node 31901160 ⟨3,3,false,p1280,b1280⟩ (.node 31317717 ⟨3,3,false,p1182,b1182⟩ (.node 31123236 ⟨3,3,false,p1181,b1181⟩ .empty .empty) (.node 31512198 ⟨3,4,false,p1183,b1183⟩ .empty .empty)) (.node 32290122 ⟨3,3,false,p1282,b1282⟩ (.node 32095641 ⟨3,3,false,p1281,b1281⟩ .empty .empty) (.node 32484603 ⟨3,4,false,p1283,b1283⟩ .empty .empty))))
theorem b851 : SubtreeBound4 4 3 false p851 :=
  checkPartition4_sound d851 _ _ _ _ (by decide +kernel)
noncomputable def p1380 : PartialMachine 4 := unpackPartial4 28595004
noncomputable def d1380 : SubtreeDB4 := (.node 1057788456 ⟨3,4,false,p1725,b1725⟩ (.node 628957851 ⟨3,4,false,p1545,b1545⟩ (.node 371659488 ⟨3,4,false,p1495,b1495⟩ (.node 285893367 ⟨3,4,false,p1382,b1382⟩ (.node 200127246 ⟨3,4,false,p1381,b1381⟩ .empty .empty) .empty) (.node 457425609 ⟨3,4,false,p1544,b1544⟩ .empty .empty)) (.node 800490093 ⟨3,4,false,p1675,b1675⟩ (.node 714723972 ⟨3,4,false,p1546,b1546⟩ .empty .empty) (.node 886256214 ⟨3,4,false,p1724,b1724⟩ .empty .empty))) (.node 1486619061 ⟨3,4,false,p2129,b2129⟩ (.node 1229320698 ⟨3,4,false,p2015,b2015⟩ (.node 1143554577 ⟨3,4,false,p1886,b1886⟩ .empty .empty) (.node 1315086819 ⟨3,4,false,p2128,b2128⟩ .empty .empty)) (.node 1658151303 ⟨3,4,false,p2131,b2131⟩ (.node 1572385182 ⟨3,4,false,p2130,b2130⟩ .empty .empty) (.node 1743917424 ⟨3,4,false,p2228,b2228⟩ .empty .empty))))
theorem b1380 : SubtreeBound4 4 4 false p1380 :=
  checkPartition4_sound d1380 _ _ _ _ (by decide +kernel)
noncomputable def p2230 : PartialMachine 4 := unpackPartial4 28595067
noncomputable def d2230 : SubtreeDB4 := (.node 30928839 ⟨3,3,false,p2671,b2671⟩ (.node 29956434 ⟨3,3,false,p2443,b2443⟩ (.node 29372991 ⟨3,3,false,p2313,b2313⟩ (.node 29178510 ⟨3,3,false,p2312,b2312⟩ (.node 28984029 ⟨3,3,false,p2231,b2231⟩ .empty .empty) .empty) (.node 29567472 ⟨3,4,false,p2314,b2314⟩ .empty .empty)) (.node 30345396 ⟨3,3,false,p2525,b2525⟩ (.node 30150915 ⟨3,3,false,p2444,b2444⟩ .empty .empty) (.node 30539877 ⟨3,4,false,p2526,b2526⟩ .empty .empty))) (.node 31901244 ⟨3,3,false,p2899,b2899⟩ (.node 31317801 ⟨3,3,false,p2753,b2753⟩ (.node 31123320 ⟨3,3,false,p2752,b2752⟩ .empty .empty) (.node 31512282 ⟨3,4,false,p2754,b2754⟩ .empty .empty)) (.node 32290206 ⟨3,3,false,p2981,b2981⟩ (.node 32095725 ⟨3,3,false,p2900,b2900⟩ .empty .empty) (.node 32484687 ⟨3,4,false,p2982,b2982⟩ .empty .empty))))
theorem b2230 : SubtreeBound4 4 3 false p2230 :=
  checkPartition4_sound d2230 _ _ _ _ (by decide +kernel)
noncomputable def p3143 : PartialMachine 4 := unpackPartial4 28595088
noncomputable def d3143 : SubtreeDB4 := (.node 30928860 ⟨3,3,false,p3376,b3376⟩ (.node 29956455 ⟨3,3,false,p3196,b3196⟩ (.node 29373012 ⟨3,3,false,p3146,b3146⟩ (.node 29178531 ⟨3,3,false,p3145,b3145⟩ (.node 28984050 ⟨3,3,false,p3144,b3144⟩ .empty .empty) .empty) (.node 29567493 ⟨3,4,false,p3147,b3147⟩ .empty .empty)) (.node 30345417 ⟨3,3,false,p3278,b3278⟩ (.node 30150936 ⟨3,3,false,p3197,b3197⟩ .empty .empty) (.node 30539898 ⟨3,4,false,p3279,b3279⟩ .empty .empty))) (.node 31901265 ⟨3,3,false,p3556,b3556⟩ (.node 31317822 ⟨3,3,false,p3458,b3458⟩ (.node 31123341 ⟨3,3,false,p3457,b3457⟩ .empty .empty) (.node 31512303 ⟨3,4,false,p3459,b3459⟩ .empty .empty)) (.node 32290227 ⟨3,3,false,p3558,b3558⟩ (.node 32095746 ⟨3,3,false,p3557,b3557⟩ .empty .empty) (.node 32484708 ⟨3,4,false,p3559,b3559⟩ .empty .empty))))
theorem b3143 : SubtreeBound4 4 3 false p3143 :=
  checkPartition4_sound d3143 _ _ _ _ (by decide +kernel)
noncomputable def p3656 : PartialMachine 4 := unpackPartial4 28595109
noncomputable def d3656 : SubtreeDB4 := (.node 1057788561 ⟨3,4,false,p4001,b4001⟩ (.node 628957956 ⟨3,4,false,p3821,b3821⟩ (.node 371659593 ⟨3,4,false,p3771,b3771⟩ (.node 285893472 ⟨3,4,false,p3658,b3658⟩ (.node 200127351 ⟨3,4,false,p3657,b3657⟩ .empty .empty) .empty) (.node 457425714 ⟨3,4,false,p3820,b3820⟩ .empty .empty)) (.node 800490198 ⟨3,4,false,p3951,b3951⟩ (.node 714724077 ⟨3,4,false,p3822,b3822⟩ .empty .empty) (.node 886256319 ⟨3,4,false,p4000,b4000⟩ .empty .empty))) (.node 1486619166 ⟨3,4,false,p4421,b4421⟩ (.node 1229320803 ⟨3,4,false,p4307,b4307⟩ (.node 1143554682 ⟨3,4,false,p4162,b4162⟩ .empty .empty) (.node 1315086924 ⟨3,4,false,p4420,b4420⟩ .empty .empty)) (.node 1658151408 ⟨3,4,false,p4423,b4423⟩ (.node 1572385287 ⟨3,4,false,p4422,b4422⟩ .empty .empty) (.node 1743917529 ⟨3,4,false,p4536,b4536⟩ .empty .empty))))
theorem b3656 : SubtreeBound4 4 4 false p3656 :=
  checkPartition4_sound d3656 _ _ _ _ (by decide +kernel)
noncomputable def p4537 : PartialMachine 4 := unpackPartial4 28595151
noncomputable def d4537 : SubtreeDB4 := (.node 28706283 ⟨3,3,false,p5122,b5122⟩ (.node 28659978 ⟨3,3,false,p4814,b4814⟩ (.node 28632195 ⟨3,3,false,p4620,b4620⟩ (.node 28622934 ⟨3,3,false,p4539,b4539⟩ (.node 28613673 ⟨3,3,false,p4538,b4538⟩ .empty .empty) .empty) (.node 28641456 ⟨3,4,false,p4621,b4621⟩ .empty .empty)) (.node 28678500 ⟨3,3,false,p4896,b4896⟩ (.node 28669239 ⟨3,3,false,p4815,b4815⟩ .empty .empty) (.node 28687761 ⟨3,4,false,p4977,b4977⟩ .empty .empty))) (.node 28752588 ⟨3,3,false,p5366,b5366⟩ (.node 28724805 ⟨3,3,false,p5204,b5204⟩ (.node 28715544 ⟨3,3,false,p5123,b5123⟩ .empty .empty) (.node 28734066 ⟨3,4,false,p5205,b5205⟩ .empty .empty)) (.node 28771110 ⟨3,3,false,p5368,b5368⟩ (.node 28761849 ⟨3,3,false,p5367,b5367⟩ .empty .empty) (.node 28780371 ⟨3,4,false,p5449,b5449⟩ .empty .empty))))
theorem b4537 : SubtreeBound4 4 3 false p4537 :=
  checkPartition4_sound d4537 _ _ _ _ (by decide +kernel)
noncomputable def p5594 : PartialMachine 4 := unpackPartial4 28595172
noncomputable def d5594 : SubtreeDB4 := (.node 30928944 ⟨3,3,false,p5955,b5955⟩ (.node 29956539 ⟨3,3,false,p5711,b5711⟩ (.node 29373096 ⟨3,3,false,p5597,b5597⟩ (.node 29178615 ⟨3,3,false,p5596,b5596⟩ (.node 28984134 ⟨3,3,false,p5595,b5595⟩ .empty .empty) .empty) (.node 29567577 ⟨3,4,false,p5598,b5598⟩ .empty .empty)) (.node 30345501 ⟨3,3,false,p5793,b5793⟩ (.node 30151020 ⟨3,3,false,p5712,b5712⟩ .empty .empty) (.node 30539982 ⟨3,4,false,p5794,b5794⟩ .empty .empty))) (.node 31901349 ⟨3,3,false,p6151,b6151⟩ (.node 31317906 ⟨3,3,false,p6037,b6037⟩ (.node 31123425 ⟨3,3,false,p6036,b6036⟩ .empty .empty) (.node 31512387 ⟨3,4,false,p6038,b6038⟩ .empty .empty)) (.node 32290311 ⟨3,3,false,p6313,b6313⟩ (.node 32095830 ⟨3,3,false,p6232,b6232⟩ .empty .empty) (.node 32484792 ⟨3,4,false,p6314,b6314⟩ .empty .empty))))
theorem b5594 : SubtreeBound4 4 3 false p5594 :=
  checkPartition4_sound d5594 _ _ _ _ (by decide +kernel)
noncomputable def p6491 : PartialMachine 4 := unpackPartial4 28595193
noncomputable def d6491 : SubtreeDB4 := (.node 30928965 ⟨3,3,false,p6836,b6836⟩ (.node 29956560 ⟨3,3,false,p6608,b6608⟩ (.node 29373117 ⟨3,3,false,p6494,b6494⟩ (.node 29178636 ⟨3,3,false,p6493,b6493⟩ (.node 28984155 ⟨3,3,false,p6492,b6492⟩ .empty .empty) .empty) (.node 29567598 ⟨3,4,false,p6495,b6495⟩ .empty .empty)) (.node 30345522 ⟨3,3,false,p6690,b6690⟩ (.node 30151041 ⟨3,3,false,p6609,b6609⟩ .empty .empty) (.node 30540003 ⟨3,4,false,p6691,b6691⟩ .empty .empty))) (.node 31901370 ⟨3,3,false,p7032,b7032⟩ (.node 31317927 ⟨3,3,false,p6918,b6918⟩ (.node 31123446 ⟨3,3,false,p6917,b6917⟩ .empty .empty) (.node 31512408 ⟨3,4,false,p6919,b6919⟩ .empty .empty)) (.node 32290332 ⟨3,3,false,p7114,b7114⟩ (.node 32095851 ⟨3,3,false,p7033,b7033⟩ .empty .empty) (.node 32484813 ⟨3,4,false,p7115,b7115⟩ .empty .empty))))
theorem b6491 : SubtreeBound4 4 3 false p6491 :=
  checkPartition4_sound d6491 _ _ _ _ (by decide +kernel)
noncomputable def p7260 : PartialMachine 4 := unpackPartial4 28595214
noncomputable def d7260 : SubtreeDB4 := (.node 1057788666 ⟨3,4,false,p7829,b7829⟩ (.node 628958061 ⟨3,4,false,p7505,b7505⟩ (.node 371659698 ⟨3,4,false,p7407,b7407⟩ (.node 285893577 ⟨3,4,false,p7262,b7262⟩ (.node 200127456 ⟨3,4,false,p7261,b7261⟩ .empty .empty) .empty) (.node 457425819 ⟨3,4,false,p7504,b7504⟩ .empty .empty)) (.node 800490303 ⟨3,4,false,p7683,b7683⟩ (.node 714724182 ⟨3,4,false,p7506,b7506⟩ .empty .empty) (.node 886256424 ⟨3,4,false,p7684,b7684⟩ .empty .empty))) (.node 1486619271 ⟨3,4,false,p8233,b8233⟩ (.node 1229320908 ⟨3,4,false,p8119,b8119⟩ (.node 1143554787 ⟨3,4,false,p7990,b7990⟩ .empty .empty) (.node 1315087029 ⟨3,4,false,p8232,b8232⟩ .empty .empty)) (.node 1658151513 ⟨3,4,false,p8507,b8507⟩ (.node 1572385392 ⟨3,4,false,p8378,b8378⟩ .empty .empty) (.node 1743917634 ⟨3,4,false,p8508,b8508⟩ .empty .empty))))
theorem b7260 : SubtreeBound4 4 4 false p7260 :=
  checkPartition4_sound d7260 _ _ _ _ (by decide +kernel)
noncomputable def p8607 : PartialMachine 4 := unpackPartial4 28595298
noncomputable def d8607 : SubtreeDB4 := (.node 30929070 ⟨3,3,false,p9064,b9064⟩ (.node 29956665 ⟨3,3,false,p8884,b8884⟩ (.node 29373222 ⟨3,3,false,p8690,b8690⟩ (.node 29178741 ⟨3,3,false,p8609,b8609⟩ (.node 28984260 ⟨3,3,false,p8608,b8608⟩ .empty .empty) .empty) (.node 29567703 ⟨3,4,false,p8691,b8691⟩ .empty .empty)) (.node 30345627 ⟨3,3,false,p8966,b8966⟩ (.node 30151146 ⟨3,3,false,p8885,b8885⟩ .empty .empty) (.node 30540108 ⟨3,4,false,p8967,b8967⟩ .empty .empty))) (.node 31901475 ⟨3,3,false,p9340,b9340⟩ (.node 31318032 ⟨3,3,false,p9146,b9146⟩ (.node 31123551 ⟨3,3,false,p9065,b9065⟩ .empty .empty) (.node 31512513 ⟨3,4,false,p9147,b9147⟩ .empty .empty)) (.node 32290437 ⟨3,3,false,p9342,b9342⟩ (.node 32095956 ⟨3,3,false,p9341,b9341⟩ .empty .empty) (.node 32484918 ⟨3,4,false,p9343,b9343⟩ .empty .empty))))
theorem b8607 : SubtreeBound4 4 3 false p8607 :=
  checkPartition4_sound d8607 _ _ _ _ (by decide +kernel)
noncomputable def p9440 : PartialMachine 4 := unpackPartial4 28595319
noncomputable def d9440 : SubtreeDB4 := (.node 1057788771 ⟨3,4,false,p10073,b10073⟩ (.node 628958166 ⟨3,4,false,p9781,b9781⟩ (.node 371659803 ⟨3,4,false,p9635,b9635⟩ (.node 285893682 ⟨3,4,false,p9442,b9442⟩ (.node 200127561 ⟨3,4,false,p9441,b9441⟩ .empty .empty) .empty) (.node 457425924 ⟨3,4,false,p9636,b9636⟩ .empty .empty)) (.node 800490408 ⟨3,4,false,p9991,b9991⟩ (.node 714724287 ⟨3,4,false,p9782,b9782⟩ .empty .empty) (.node 886256529 ⟨3,4,false,p10072,b10072⟩ .empty .empty))) (.node 1486619376 ⟨3,4,false,p10541,b10541⟩ (.node 1229321013 ⟨3,4,false,p10411,b10411⟩ (.node 1143554892 ⟨3,4,false,p10218,b10218⟩ .empty .empty) (.node 1315087134 ⟨3,4,false,p10412,b10412⟩ .empty .empty)) (.node 1658151618 ⟨3,4,false,p10543,b10543⟩ (.node 1572385497 ⟨3,4,false,p10542,b10542⟩ .empty .empty) (.node 1743917739 ⟨3,4,false,p10656,b10656⟩ .empty .empty))))
theorem b9440 : SubtreeBound4 4 4 false p9440 :=
  checkPartition4_sound d9440 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part171
