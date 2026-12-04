import SchneewolfMath.BusyBeaver.BB4.Part124Join000
import SchneewolfMath.BusyBeaver.BB4.Part124Join001
import SchneewolfMath.BusyBeaver.BB4.Part124Join002
import SchneewolfMath.BusyBeaver.BB4.Part124Join003
import SchneewolfMath.BusyBeaver.BB4.Part124Tree000
import SchneewolfMath.BusyBeaver.BB4.Part124Tree002
import SchneewolfMath.BusyBeaver.BB4.Part124Tree003
import SchneewolfMath.BusyBeaver.BB4.Part124Tree004
import SchneewolfMath.BusyBeaver.BB4.Part124Tree005
import SchneewolfMath.BusyBeaver.BB4.Part124Tree007
import SchneewolfMath.BusyBeaver.BB4.Part124Tree010
import SchneewolfMath.BusyBeaver.BB4.Part124Tree011
import SchneewolfMath.BusyBeaver.BB4.Part124Tree013
import SchneewolfMath.BusyBeaver.BB4.Part124Tree014
import SchneewolfMath.BusyBeaver.BB4.Part124Tree017
import SchneewolfMath.BusyBeaver.BB4.Part124Tree018
import SchneewolfMath.BusyBeaver.BB4.Part124Tree020
import SchneewolfMath.BusyBeaver.BB4.Part124Tree023
import SchneewolfMath.BusyBeaver.BB4.Part124Tree025
import SchneewolfMath.BusyBeaver.BB4.Part124Tree028
import SchneewolfMath.BusyBeaver.BB4.Part124Tree029
import SchneewolfMath.BusyBeaver.BB4.Part124Tree030
import SchneewolfMath.BusyBeaver.BB4.Part124Tree032
import SchneewolfMath.BusyBeaver.BB4.Part124Tree033
import SchneewolfMath.BusyBeaver.BB4.Part124Tree034
import SchneewolfMath.BusyBeaver.BB4.Part124Tree036
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part124
noncomputable def p1 : PartialMachine 4 := unpackPartial4 253216044
noncomputable def d1 : SubtreeDB4 := (.node 253216296 ⟨3,4,false,p154,b154⟩ (.node 253216191 ⟨3,4,false,p86,b86⟩ (.node 253216128 ⟨3,4,false,p52,b52⟩ (.node 253216107 ⟨3,4,false,p3,b3⟩ (.node 253216086 ⟨3,4,false,p2,b2⟩ .empty .empty) .empty) (.node 253216149 ⟨3,4,false,p85,b85⟩ .empty .empty)) (.node 253216233 ⟨3,4,false,p120,b120⟩ (.node 253216212 ⟨3,4,false,p87,b87⟩ .empty .empty) (.node 253216254 ⟨3,4,false,p153,b153⟩ .empty .empty))) (.node 253216401 ⟨3,4,false,p542,b542⟩ (.node 253216338 ⟨3,4,false,p412,b412⟩ (.node 253216317 ⟨3,4,false,p331,b331⟩ .empty .empty) (.node 253216359 ⟨3,4,false,p541,b541⟩ .empty .empty)) (.node 253216443 ⟨3,4,false,p544,b544⟩ (.node 253216422 ⟨3,4,false,p543,b543⟩ .empty .empty) (.node 253216464 ⟨3,4,false,p641,b641⟩ .empty .empty))))
theorem b1 : SubtreeBound4 4 4 false p1 :=
  checkPartition4_sound d1 _ _ _ _ (by decide +kernel)
noncomputable def p642 : PartialMachine 4 := unpackPartial4 338982165
noncomputable def d642 : SubtreeDB4 := (.node 339093297 ⟨3,4,false,p795,b795⟩ (.node 339046992 ⟨3,4,false,p727,b727⟩ (.node 339019209 ⟨3,4,false,p661,b661⟩ (.node 339009948 ⟨3,4,false,p644,b644⟩ (.node 339000687 ⟨3,4,false,p643,b643⟩ .empty .empty) .empty) (.node 339028470 ⟨3,4,false,p678,b678⟩ .empty .empty)) (.node 339065514 ⟨3,4,false,p761,b761⟩ (.node 339056253 ⟨3,4,false,p728,b728⟩ .empty .empty) (.node 339074775 ⟨3,4,false,p778,b778⟩ .empty .empty))) (.node 339139602 ⟨3,4,false,p1167,b1167⟩ (.node 339111819 ⟨3,4,false,p973,b973⟩ (.node 339102558 ⟨3,4,false,p940,b940⟩ .empty .empty) (.node 339121080 ⟨3,4,false,p1102,b1102⟩ .empty .empty)) (.node 339158124 ⟨3,4,false,p1169,b1169⟩ (.node 339148863 ⟨3,4,false,p1168,b1168⟩ .empty .empty) (.node 339167385 ⟨3,4,false,p1266,b1266⟩ .empty .empty))))
theorem b642 : SubtreeBound4 4 4 false p642 :=
  checkPartition4_sound d642 _ _ _ _ (by decide +kernel)
noncomputable def p1268 : PartialMachine 4 := unpackPartial4 510514407
noncomputable def d1268 : SubtreeDB4 := (.node 22123576899 ⟨3,4,false,p1421,b1421⟩ (.node 13118134194 ⟨3,4,false,p1353,b1353⟩ (.node 7714868571 ⟨3,4,false,p1319,b1319⟩ (.node 5913780030 ⟨3,4,false,p1270,b1270⟩ (.node 4112691489 ⟨3,4,false,p1269,b1269⟩ .empty .empty) .empty) (.node 9515957112 ⟨3,4,false,p1352,b1352⟩ .empty .empty)) (.node 16720311276 ⟨3,4,false,p1387,b1387⟩ (.node 14919222735 ⟨3,4,false,p1354,b1354⟩ .empty .empty) (.node 18521399817 ⟨3,4,false,p1420,b1420⟩ .empty .empty))) (.node 31129019604 ⟨3,4,false,p1793,b1793⟩ (.node 25725753981 ⟨3,4,false,p1695,b1695⟩ (.node 23924665440 ⟨3,4,false,p1614,b1614⟩ .empty .empty) (.node 27526842522 ⟨3,4,false,p1792,b1792⟩ .empty .empty)) (.node 34731196686 ⟨3,4,false,p1795,b1795⟩ (.node 32930108145 ⟨3,4,false,p1794,b1794⟩ .empty .empty) (.node 36532285227 ⟨3,4,false,p1876,b1876⟩ .empty .empty))))
theorem b1268 : SubtreeBound4 4 4 false p1268 :=
  checkPartition4_sound d1268 _ _ _ _ (by decide +kernel)
noncomputable def p1878 : PartialMachine 4 := unpackPartial4 767812770
noncomputable def d1878 : SubtreeDB4 := (.node 770146542 ⟨3,4,false,p2031,b2031⟩ (.node 769174137 ⟨3,4,false,p2027,b2027⟩ (.node 768590694 ⟨3,4,false,p1977,b1977⟩ (.node 768396213 ⟨3,4,false,p1944,b1944⟩ (.node 768201732 ⟨3,4,false,p1879,b1879⟩ .empty .empty) .empty) (.node 768785175 ⟨3,4,false,p1978,b1978⟩ .empty .empty)) (.node 769563099 ⟨3,4,false,p2029,b2029⟩ (.node 769368618 ⟨3,4,false,p2028,b2028⟩ .empty .empty) (.node 769757580 ⟨3,4,false,p2030,b2030⟩ .empty .empty))) (.node 771118947 ⟨3,4,false,p2675,b2675⟩ (.node 770535504 ⟨3,4,false,p2353,b2353⟩ (.node 770341023 ⟨3,4,false,p2240,b2240⟩ .empty .empty) (.node 770729985 ⟨3,4,false,p2450,b2450⟩ .empty .empty)) (.node 771507909 ⟨3,4,false,p2677,b2677⟩ (.node 771313428 ⟨3,4,false,p2676,b2676⟩ .empty .empty) (.node 771702390 ⟨3,4,false,p2678,b2678⟩ .empty .empty))))
theorem b1878 : SubtreeBound4 4 4 false p1878 :=
  checkPartition4_sound d1878 _ _ _ _ (by decide +kernel)
noncomputable def p2679 : PartialMachine 4 := unpackPartial4 853578891
noncomputable def d2679 : SubtreeDB4 := (.node 855912663 ⟨3,4,false,p2688,b2688⟩ (.node 854940258 ⟨3,4,false,p2684,b2684⟩ (.node 854356815 ⟨3,4,false,p2682,b2682⟩ (.node 854162334 ⟨3,4,false,p2681,b2681⟩ (.node 853967853 ⟨3,4,false,p2680,b2680⟩ .empty .empty) .empty) (.node 854551296 ⟨3,4,false,p2683,b2683⟩ .empty .empty)) (.node 855329220 ⟨3,4,false,p2686,b2686⟩ (.node 855134739 ⟨3,4,false,p2685,b2685⟩ .empty .empty) (.node 855523701 ⟨3,4,false,p2687,b2687⟩ .empty .empty))) (.node 856885068 ⟨3,4,false,p2964,b2964⟩ (.node 856301625 ⟨3,4,false,p2818,b2818⟩ (.node 856107144 ⟨3,4,false,p2817,b2817⟩ .empty .empty) (.node 856496106 ⟨3,4,false,p2963,b2963⟩ .empty .empty)) (.node 857274030 ⟨3,4,false,p2966,b2966⟩ (.node 857079549 ⟨3,4,false,p2965,b2965⟩ .empty .empty) (.node 857468511 ⟨3,4,false,p2967,b2967⟩ .empty .empty))))
theorem b2679 : SubtreeBound4 4 4 false p2679 :=
  checkPartition4_sound d2679 _ _ _ _ (by decide +kernel)
noncomputable def p2969 : PartialMachine 4 := unpackPartial4 1110877254
noncomputable def d2969 : SubtreeDB4 := (.node 1110877506 ⟨3,4,false,p3778,b3778⟩ (.node 1110877401 ⟨3,4,false,p3422,b3422⟩ (.node 1110877338 ⟨3,4,false,p3084,b3084⟩ (.node 1110877317 ⟨3,4,false,p2971,b2971⟩ (.node 1110877296 ⟨3,4,false,p2970,b2970⟩ .empty .empty) .empty) (.node 1110877359 ⟨3,4,false,p3213,b3213⟩ .empty .empty)) (.node 1110877443 ⟨3,4,false,p3584,b3584⟩ (.node 1110877422 ⟨3,4,false,p3423,b3423⟩ .empty .empty) (.node 1110877464 ⟨3,4,false,p3585,b3585⟩ .empty .empty))) (.node 1110877611 ⟨3,4,false,p4470,b4470⟩ (.node 1110877548 ⟨3,4,false,p4084,b4084⟩ (.node 1110877527 ⟨3,4,false,p3939,b3939⟩ .empty .empty) (.node 1110877569 ⟨3,4,false,p4261,b4261⟩ .empty .empty)) (.node 1110877653 ⟨3,4,false,p4616,b4616⟩ (.node 1110877632 ⟨3,4,false,p4471,b4471⟩ .empty .empty) (.node 1110877674 ⟨3,4,false,p4617,b4617⟩ .empty .empty))))
theorem b2969 : SubtreeBound4 4 4 false p2969 :=
  checkPartition4_sound d2969 _ _ _ _ (by decide +kernel)
noncomputable def p4762 : PartialMachine 4 := unpackPartial4 1196643375
noncomputable def d4762 : SubtreeDB4 := (.node 1196754507 ⟨3,4,false,p5283,b5283⟩ (.node 1196708202 ⟨3,4,false,p4895,b4895⟩ (.node 1196680419 ⟨3,4,false,p4781,b4781⟩ (.node 1196671158 ⟨3,4,false,p4764,b4764⟩ (.node 1196661897 ⟨3,4,false,p4763,b4763⟩ .empty .empty) .empty) (.node 1196689680 ⟨3,4,false,p4814,b4814⟩ .empty .empty)) (.node 1196726724 ⟨3,4,false,p5105,b5105⟩ (.node 1196717463 ⟨3,4,false,p5072,b5072⟩ .empty .empty) (.node 1196735985 ⟨3,4,false,p5106,b5106⟩ .empty .empty))) (.node 1196800812 ⟨3,4,false,p5751,b5751⟩ (.node 1196773029 ⟨3,4,false,p5509,b5509⟩ (.node 1196763768 ⟨3,4,false,p5460,b5460⟩ .empty .empty) (.node 1196782290 ⟨3,4,false,p5654,b5654⟩ .empty .empty)) (.node 1196819334 ⟨3,4,false,p5881,b5881⟩ (.node 1196810073 ⟨3,4,false,p5880,b5880⟩ .empty .empty) (.node 1196828595 ⟨3,4,false,p5882,b5882⟩ .empty .empty))))
theorem b4762 : SubtreeBound4 4 4 false p4762 :=
  checkPartition4_sound d4762 _ _ _ _ (by decide +kernel)
noncomputable def p6027 : PartialMachine 4 := unpackPartial4 1282409496
noncomputable def d6027 : SubtreeDB4 := (.node 22895471988 ⟨3,4,false,p6788,b6788⟩ (.node 13890029283 ⟨3,4,false,p6512,b6512⟩ (.node 8486763660 ⟨3,4,false,p6414,b6414⟩ (.node 6685675119 ⟨3,4,false,p6221,b6221⟩ (.node 4884586578 ⟨3,4,false,p6028,b6028⟩ .empty .empty) .empty) (.node 10287852201 ⟨3,4,false,p6415,b6415⟩ .empty .empty)) (.node 17492206365 ⟨3,4,false,p6610,b6610⟩ (.node 15691117824 ⟨3,4,false,p6513,b6513⟩ .empty .empty) (.node 19293294906 ⟨3,4,false,p6643,b6643⟩ .empty .empty))) (.node 31900914693 ⟨3,4,false,p7256,b7256⟩ (.node 26497649070 ⟨3,4,false,p7158,b7158⟩ (.node 24696560529 ⟨3,4,false,p6965,b6965⟩ .empty .empty) (.node 28298737611 ⟨3,4,false,p7159,b7159⟩ .empty .empty)) (.node 35503091775 ⟨3,4,false,p7258,b7258⟩ (.node 33702003234 ⟨3,4,false,p7257,b7257⟩ .empty .empty) (.node 37304180316 ⟨3,4,false,p7339,b7339⟩ .empty .empty))))
theorem b6027 : SubtreeBound4 4 4 false p6027 :=
  checkPartition4_sound d6027 _ _ _ _ (by decide +kernel)
noncomputable def p7340 : PartialMachine 4 := unpackPartial4 1368175617
noncomputable def d7340 : SubtreeDB4 := (.node 22981238109 ⟨3,4,false,p7765,b7765⟩ (.node 13975795404 ⟨3,4,false,p7473,b7473⟩ (.node 8572529781 ⟨3,4,false,p7407,b7407⟩ (.node 6771441240 ⟨3,4,false,p7342,b7342⟩ (.node 4970352699 ⟨3,4,false,p7341,b7341⟩ .empty .empty) .empty) (.node 10373618322 ⟨3,4,false,p7472,b7472⟩ .empty .empty)) (.node 17577972486 ⟨3,4,false,p7763,b7763⟩ (.node 15776883945 ⟨3,4,false,p7618,b7618⟩ .empty .empty) (.node 19379061027 ⟨3,4,false,p7764,b7764⟩ .empty .empty))) (.node 31986680814 ⟨3,4,false,p8169,b8169⟩ (.node 26583415191 ⟨3,4,false,p8071,b8071⟩ (.node 24782326650 ⟨3,4,false,p7974,b7974⟩ .empty .empty) (.node 28384503732 ⟨3,4,false,p8168,b8168⟩ .empty .empty)) (.node 35588857896 ⟨3,4,false,p8411,b8411⟩ (.node 33787769355 ⟨3,4,false,p8282,b8282⟩ .empty .empty) (.node 37389946437 ⟨3,4,false,p8412,b8412⟩ .empty .empty))))
theorem b7340 : SubtreeBound4 4 4 false p7340 :=
  checkPartition4_sound d7340 _ _ _ _ (by decide +kernel)
noncomputable def p8415 : PartialMachine 4 := unpackPartial4 1711240101
noncomputable def d8415 : SubtreeDB4 := (.node 1713573873 ⟨3,4,false,p8712,b8712⟩ (.node 1712601468 ⟨3,4,false,p8708,b8708⟩ (.node 1712018025 ⟨3,4,false,p8626,b8626⟩ (.node 1711823544 ⟨3,4,false,p8529,b8529⟩ (.node 1711629063 ⟨3,4,false,p8416,b8416⟩ .empty .empty) .empty) (.node 1712212506 ⟨3,4,false,p8627,b8627⟩ .empty .empty)) (.node 1712990430 ⟨3,4,false,p8710,b8710⟩ (.node 1712795949 ⟨3,4,false,p8709,b8709⟩ .empty .empty) (.node 1713184911 ⟨3,4,false,p8711,b8711⟩ .empty .empty))) (.node 1714546278 ⟨3,4,false,p9276,b9276⟩ (.node 1713962835 ⟨3,4,false,p9050,b9050⟩ (.node 1713768354 ⟨3,4,false,p8889,b8889⟩ .empty .empty) (.node 1714157316 ⟨3,4,false,p9131,b9131⟩ .empty .empty)) (.node 1714935240 ⟨3,4,false,p9278,b9278⟩ (.node 1714740759 ⟨3,4,false,p9277,b9277⟩ .empty .empty) (.node 1715129721 ⟨3,4,false,p9279,b9279⟩ .empty .empty))))
theorem b8415 : SubtreeBound4 4 4 false p8415 :=
  checkPartition4_sound d8415 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part124
