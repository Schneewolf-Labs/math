import SchneewolfMath.BusyBeaver.BB4.Part182Join000
import SchneewolfMath.BusyBeaver.BB4.Part182Join001
import SchneewolfMath.BusyBeaver.BB4.Part182Join002
import SchneewolfMath.BusyBeaver.BB4.Part182Join003
import SchneewolfMath.BusyBeaver.BB4.Part182Join004
import SchneewolfMath.BusyBeaver.BB4.Part182Join005
import SchneewolfMath.BusyBeaver.BB4.Part182Tree000
import SchneewolfMath.BusyBeaver.BB4.Part182Tree001
import SchneewolfMath.BusyBeaver.BB4.Part182Tree005
import SchneewolfMath.BusyBeaver.BB4.Part182Tree006
import SchneewolfMath.BusyBeaver.BB4.Part182Tree007
import SchneewolfMath.BusyBeaver.BB4.Part182Tree011
import SchneewolfMath.BusyBeaver.BB4.Part182Tree013
import SchneewolfMath.BusyBeaver.BB4.Part182Tree014
import SchneewolfMath.BusyBeaver.BB4.Part182Tree016
import SchneewolfMath.BusyBeaver.BB4.Part182Tree017
import SchneewolfMath.BusyBeaver.BB4.Part182Tree018
import SchneewolfMath.BusyBeaver.BB4.Part182Tree020
import SchneewolfMath.BusyBeaver.BB4.Part182Tree024
import SchneewolfMath.BusyBeaver.BB4.Part182Tree028
import SchneewolfMath.BusyBeaver.BB4.Part182Tree029
import SchneewolfMath.BusyBeaver.BB4.Part182Tree031
import SchneewolfMath.BusyBeaver.BB4.Part182Tree032
import SchneewolfMath.BusyBeaver.BB4.Part182Tree033
import SchneewolfMath.BusyBeaver.BB4.Part182Tree035
import SchneewolfMath.BusyBeaver.BB4.Part182Tree037
import SchneewolfMath.BusyBeaver.BB4.Part182Tree042
import SchneewolfMath.BusyBeaver.BB4.Part182Tree043
import SchneewolfMath.BusyBeaver.BB4.Part182Tree049
import SchneewolfMath.BusyBeaver.BB4.Part182Tree050
import SchneewolfMath.BusyBeaver.BB4.Part182Tree052
import SchneewolfMath.BusyBeaver.BB4.Part182Tree053
import SchneewolfMath.BusyBeaver.BB4.Part182Tree054
import SchneewolfMath.BusyBeaver.BB4.Part182Tree056
import SchneewolfMath.BusyBeaver.BB4.Part182Tree058
import SchneewolfMath.BusyBeaver.BB4.Part182Tree059
import SchneewolfMath.BusyBeaver.BB4.Part182Tree060
import SchneewolfMath.BusyBeaver.BB4.Part182Tree061
import SchneewolfMath.BusyBeaver.BB4.Part182Tree062
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part182
noncomputable def p1 : PartialMachine 4 := unpackPartial4 3683865294
noncomputable def d1 : SubtreeDB4 := (.node 3683865546 ⟨3,4,false,p810,b810⟩ (.node 3683865441 ⟨3,4,false,p422,b422⟩ (.node 3683865378 ⟨3,4,false,p148,b148⟩ (.node 3683865357 ⟨3,4,false,p3,b3⟩ (.node 3683865336 ⟨3,4,false,p2,b2⟩ .empty .empty) .empty) (.node 3683865399 ⟨3,4,false,p277,b277⟩ .empty .empty)) (.node 3683865483 ⟨3,4,false,p552,b552⟩ (.node 3683865462 ⟨3,4,false,p423,b423⟩ .empty .empty) (.node 3683865504 ⟨3,4,false,p665,b665⟩ .empty .empty))) (.node 3683865651 ⟨3,4,false,p1374,b1374⟩ (.node 3683865588 ⟨3,4,false,p1084,b1084⟩ (.node 3683865567 ⟨3,4,false,p955,b955⟩ .empty .empty) (.node 3683865609 ⟨3,4,false,p1213,b1213⟩ .empty .empty)) (.node 3683865693 ⟨3,4,false,p1376,b1376⟩ (.node 3683865672 ⟨3,4,false,p1375,b1375⟩ .empty .empty) (.node 3683865714 ⟨3,4,false,p1505,b1505⟩ .empty .empty))))
theorem b1 : SubtreeBound4 4 4 false p1 :=
  checkPartition4_sound d1 _ _ _ _ (by decide +kernel)
noncomputable def p1602 : PartialMachine 4 := unpackPartial4 5484953835
noncomputable def d1602 : SubtreeDB4 := (.node 5485064967 ⟨3,4,false,p2315,b2315⟩ (.node 5485018662 ⟨3,4,false,p1991,b1991⟩ (.node 5484990879 ⟨3,4,false,p1717,b1717⟩ (.node 5484981618 ⟨3,4,false,p1604,b1604⟩ (.node 5484972357 ⟨3,4,false,p1603,b1603⟩ .empty .empty) .empty) (.node 5485000140 ⟨3,4,false,p1830,b1830⟩ .empty .empty)) (.node 5485037184 ⟨3,4,false,p2105,b2105⟩ (.node 5485027923 ⟨3,4,false,p1992,b1992⟩ .empty .empty) (.node 5485046445 ⟨3,4,false,p2186,b2186⟩ .empty .empty))) (.node 5485111272 ⟨3,4,false,p2863,b2863⟩ (.node 5485083489 ⟨3,4,false,p2557,b2557⟩ (.node 5485074228 ⟨3,4,false,p2476,b2476⟩ .empty .empty) (.node 5485092750 ⟨3,4,false,p2670,b2670⟩ .empty .empty)) (.node 5485129794 ⟨3,4,false,p2865,b2865⟩ (.node 5485120533 ⟨3,4,false,p2864,b2864⟩ .empty .empty) (.node 5485139055 ⟨3,4,false,p3010,b3010⟩ .empty .empty))))
theorem b1602 : SubtreeBound4 4 4 false p1602 :=
  checkPartition4_sound d1602 _ _ _ _ (by decide +kernel)
noncomputable def p3139 : PartialMachine 4 := unpackPartial4 7286042376
noncomputable def d3139 : SubtreeDB4 := (.node 8315235828 ⟨3,4,false,p3772,b3772⟩ (.node 7886405223 ⟨3,4,false,p3528,b3528⟩ (.node 7629106860 ⟨3,4,false,p3478,b3478⟩ (.node 7543340739 ⟨3,4,false,p3285,b3285⟩ (.node 7457574618 ⟨3,4,false,p3140,b3140⟩ .empty .empty) .empty) (.node 7714872981 ⟨3,4,false,p3479,b3479⟩ .empty .empty)) (.node 8057937465 ⟨3,4,false,p3722,b3722⟩ (.node 7972171344 ⟨3,4,false,p3529,b3529⟩ .empty .empty) (.node 8143703586 ⟨3,4,false,p3771,b3771⟩ .empty .empty))) (.node 8744066433 ⟨3,4,false,p4224,b4224⟩ (.node 8486768070 ⟨3,4,false,p4142,b4142⟩ (.node 8401001949 ⟨3,4,false,p3949,b3949⟩ .empty .empty) (.node 8572534191 ⟨3,4,false,p4143,b4143⟩ .empty .empty)) (.node 8915598675 ⟨3,4,false,p4226,b4226⟩ (.node 8829832554 ⟨3,4,false,p4225,b4225⟩ .empty .empty) (.node 9001364796 ⟨3,4,false,p4323,b4323⟩ .empty .empty))))
theorem b3139 : SubtreeBound4 4 4 false p3139 :=
  checkPartition4_sound d3139 _ _ _ _ (by decide +kernel)
noncomputable def p4324 : PartialMachine 4 := unpackPartial4 9087130917
noncomputable def d4324 : SubtreeDB4 := (.node 10116324369 ⟨3,4,false,p4669,b4669⟩ (.node 9687493764 ⟨3,4,false,p4505,b4505⟩ (.node 9430195401 ⟨3,4,false,p4455,b4455⟩ (.node 9344429280 ⟨3,4,false,p4326,b4326⟩ (.node 9258663159 ⟨3,4,false,p4325,b4325⟩ .empty .empty) .empty) (.node 9515961522 ⟨3,4,false,p4504,b4504⟩ .empty .empty)) (.node 9859026006 ⟨3,4,false,p4619,b4619⟩ (.node 9773259885 ⟨3,4,false,p4506,b4506⟩ .empty .empty) (.node 9944792127 ⟨3,4,false,p4668,b4668⟩ .empty .empty))) (.node 10545154974 ⟨3,4,false,p5041,b5041⟩ (.node 10287856611 ⟨3,4,false,p4943,b4943⟩ (.node 10202090490 ⟨3,4,false,p4846,b4846⟩ .empty .empty) (.node 10373622732 ⟨3,4,false,p5040,b5040⟩ .empty .empty)) (.node 10716687216 ⟨3,4,false,p5043,b5043⟩ (.node 10630921095 ⟨3,4,false,p5042,b5042⟩ .empty .empty) (.node 10802453337 ⟨3,4,false,p5140,b5140⟩ .empty .empty))))
theorem b4324 : SubtreeBound4 4 4 false p4324 :=
  checkPartition4_sound d4324 _ _ _ _ (by decide +kernel)
noncomputable def p5142 : PartialMachine 4 := unpackPartial4 14490396540
noncomputable def d5142 : SubtreeDB4 := (.node 14492730312 ⟨3,4,false,p6063,b6063⟩ (.node 14491757907 ⟨3,4,false,p5755,b5755⟩ (.node 14491174464 ⟨3,4,false,p5465,b5465⟩ (.node 14490979983 ⟨3,4,false,p5368,b5368⟩ (.node 14490785502 ⟨3,4,false,p5143,b5143⟩ .empty .empty) .empty) (.node 14491368945 ⟨3,4,false,p5642,b5642⟩ .empty .empty)) (.node 14492146869 ⟨3,4,false,p5965,b5965⟩ (.node 14491952388 ⟨3,4,false,p5868,b5868⟩ .empty .empty) (.node 14492341350 ⟨3,4,false,p6062,b6062⟩ .empty .empty))) (.node 14493702717 ⟨3,4,false,p6755,b6755⟩ (.node 14493119274 ⟨3,4,false,p6417,b6417⟩ (.node 14492924793 ⟨3,4,false,p6272,b6272⟩ .empty .empty) (.node 14493313755 ⟨3,4,false,p6530,b6530⟩ .empty .empty)) (.node 14494091679 ⟨3,4,false,p6997,b6997⟩ (.node 14493897198 ⟨3,4,false,p6884,b6884⟩ .empty .empty) (.node 14494286160 ⟨3,4,false,p7094,b7094⟩ .empty .empty))))
theorem b5142 : SubtreeBound4 4 4 false p5142 :=
  checkPartition4_sound d5142 _ _ _ _ (by decide +kernel)
noncomputable def p7095 : PartialMachine 4 := unpackPartial4 16291485081
noncomputable def d7095 : SubtreeDB4 := (.node 16293818853 ⟨3,4,false,p7424,b7424⟩ (.node 16292846448 ⟨3,4,false,p7276,b7276⟩ (.node 16292263005 ⟨3,4,false,p7098,b7098⟩ (.node 16292068524 ⟨3,4,false,p7097,b7097⟩ (.node 16291874043 ⟨3,4,false,p7096,b7096⟩ .empty .empty) .empty) (.node 16292457486 ⟨3,4,false,p7195,b7195⟩ .empty .empty)) (.node 16293235410 ⟨3,4,false,p7374,b7374⟩ (.node 16293040929 ⟨3,4,false,p7277,b7277⟩ .empty .empty) (.node 16293429891 ⟨3,4,false,p7375,b7375⟩ .empty .empty))) (.node 16294791258 ⟨3,4,false,p7924,b7924⟩ (.node 16294207815 ⟨3,4,false,p7698,b7698⟩ (.node 16294013334 ⟨3,4,false,p7569,b7569⟩ .empty .empty) (.node 16294402296 ⟨3,4,false,p7779,b7779⟩ .empty .empty)) (.node 16295180220 ⟨3,4,false,p7926,b7926⟩ (.node 16294985739 ⟨3,4,false,p7925,b7925⟩ .empty .empty) (.node 16295374701 ⟨3,4,false,p7927,b7927⟩ .empty .empty))))
theorem b7095 : SubtreeBound4 4 4 false p7095 :=
  checkPartition4_sound d7095 _ _ _ _ (by decide +kernel)
noncomputable def p8008 : PartialMachine 4 := unpackPartial4 18092573622
noncomputable def d8008 : SubtreeDB4 := (.node 19121767074 ⟨3,4,false,p8353,b8353⟩ (.node 18692936469 ⟨3,4,false,p8109,b8109⟩ (.node 18435638106 ⟨3,4,false,p8011,b8011⟩ (.node 18349871985 ⟨3,4,false,p8010,b8010⟩ (.node 18264105864 ⟨3,4,false,p8009,b8009⟩ .empty .empty) .empty) (.node 18521404227 ⟨3,4,false,p8108,b8108⟩ .empty .empty)) (.node 18864468711 ⟨3,4,false,p8271,b8271⟩ (.node 18778702590 ⟨3,4,false,p8110,b8110⟩ .empty .empty) (.node 18950234832 ⟨3,4,false,p8352,b8352⟩ .empty .empty))) (.node 19550597679 ⟨3,4,false,p8821,b8821⟩ (.node 19293299316 ⟨3,4,false,p8675,b8675⟩ (.node 19207533195 ⟨3,4,false,p8514,b8514⟩ .empty .empty) (.node 19379065437 ⟨3,4,false,p8820,b8820⟩ .empty .empty)) (.node 19722129921 ⟨3,4,false,p8823,b8823⟩ (.node 19636363800 ⟨3,4,false,p8822,b8822⟩ .empty .empty) (.node 19807896042 ⟨3,4,false,p8920,b8920⟩ .empty .empty))))
theorem b8008 : SubtreeBound4 4 4 false p8008 :=
  checkPartition4_sound d8008 _ _ _ _ (by decide +kernel)
noncomputable def p8921 : PartialMachine 4 := unpackPartial4 21694750704
noncomputable def d8921 : SubtreeDB4 := (.node 21694750956 ⟨3,4,false,p9970,b9970⟩ (.node 21694750851 ⟨3,4,false,p9470,b9470⟩ (.node 21694750788 ⟨3,4,false,p9084,b9084⟩ (.node 21694750767 ⟨3,4,false,p8923,b8923⟩ (.node 21694750746 ⟨3,4,false,p8922,b8922⟩ .empty .empty) .empty) (.node 21694750809 ⟨3,4,false,p9261,b9261⟩ .empty .empty)) (.node 21694750893 ⟨3,4,false,p9664,b9664⟩ (.node 21694750872 ⟨3,4,false,p9471,b9471⟩ .empty .empty) (.node 21694750914 ⟨3,4,false,p9809,b9809⟩ .empty .empty))) (.node 21694751061 ⟨3,4,false,p10534,b10534⟩ (.node 21694750998 ⟨3,4,false,p10244,b10244⟩ (.node 21694750977 ⟨3,4,false,p10099,b10099⟩ .empty .empty) (.node 21694751019 ⟨3,4,false,p10357,b10357⟩ .empty .empty)) (.node 21694751103 ⟨3,4,false,p10680,b10680⟩ (.node 21694751082 ⟨3,4,false,p10535,b10535⟩ .empty .empty) (.node 21694751124 ⟨3,4,false,p10793,b10793⟩ .empty .empty))))
theorem b8921 : SubtreeBound4 4 4 false p8921 :=
  checkPartition4_sound d8921 _ _ _ _ (by decide +kernel)
noncomputable def p10794 : PartialMachine 4 := unpackPartial4 23495839245
noncomputable def d10794 : SubtreeDB4 := (.node 23495950377 ⟨3,4,false,p11795,b11795⟩ (.node 23495904072 ⟨3,4,false,p11263,b11263⟩ (.node 23495876289 ⟨3,4,false,p10909,b10909⟩ (.node 23495867028 ⟨3,4,false,p10796,b10796⟩ (.node 23495857767 ⟨3,4,false,p10795,b10795⟩ .empty .empty) .empty) (.node 23495885550 ⟨3,4,false,p11070,b11070⟩ .empty .empty)) (.node 23495922594 ⟨3,4,false,p11569,b11569⟩ (.node 23495913333 ⟨3,4,false,p11456,b11456⟩ .empty .empty) (.node 23495931855 ⟨3,4,false,p11714,b11714⟩ .empty .empty))) (.node 23495996682 ⟨3,4,false,p12263,b12263⟩ (.node 23495968899 ⟨3,4,false,p12005,b12005⟩ (.node 23495959638 ⟨3,4,false,p11924,b11924⟩ .empty .empty) (.node 23495978160 ⟨3,4,false,p12086,b12086⟩ .empty .empty)) (.node 23496015204 ⟨3,4,false,p12409,b12409⟩ (.node 23496005943 ⟨3,4,false,p12408,b12408⟩ .empty .empty) (.node 23496024465 ⟨3,4,false,p12522,b12522⟩ .empty .empty))))
theorem b10794 : SubtreeBound4 4 4 false p10794 :=
  checkPartition4_sound d10794 _ _ _ _ (by decide +kernel)
noncomputable def p12524 : PartialMachine 4 := unpackPartial4 27098016327
noncomputable def d12524 : SubtreeDB4 := (.node 28127209779 ⟨3,4,false,p13093,b13093⟩ (.node 27698379174 ⟨3,4,false,p12737,b12737⟩ (.node 27441080811 ⟨3,4,false,p12655,b12655⟩ (.node 27355314690 ⟨3,4,false,p12526,b12526⟩ (.node 27269548569 ⟨3,4,false,p12525,b12525⟩ .empty .empty) .empty) (.node 27526846932 ⟨3,4,false,p12736,b12736⟩ .empty .empty)) (.node 27869911416 ⟨3,4,false,p13091,b13091⟩ (.node 27784145295 ⟨3,4,false,p12882,b12882⟩ .empty .empty) (.node 27955677537 ⟨3,4,false,p13092,b13092⟩ .empty .empty))) (.node 28556040384 ⟨3,4,false,p13465,b13465⟩ (.node 28298742021 ⟨3,4,false,p13367,b13367⟩ (.node 28212975900 ⟨3,4,false,p13270,b13270⟩ .empty .empty) (.node 28384508142 ⟨3,4,false,p13464,b13464⟩ .empty .empty)) (.node 28727572626 ⟨3,4,false,p13691,b13691⟩ (.node 28641806505 ⟨3,4,false,p13562,b13562⟩ .empty .empty) (.node 28813338747 ⟨3,4,false,p13692,b13692⟩ .empty .empty))))
theorem b12524 : SubtreeBound4 4 4 false p12524 :=
  checkPartition4_sound d12524 _ _ _ _ (by decide +kernel)
noncomputable def p13695 : PartialMachine 4 := unpackPartial4 34302370491
noncomputable def d13695 : SubtreeDB4 := (.node 34304704263 ⟨3,4,false,p14232,b14232⟩ (.node 34303731858 ⟨3,4,false,p14068,b14068⟩ (.node 34303148415 ⟨3,4,false,p13970,b13970⟩ (.node 34302953934 ⟨3,4,false,p13841,b13841⟩ (.node 34302759453 ⟨3,4,false,p13696,b13696⟩ .empty .empty) .empty) (.node 34303342896 ⟨3,4,false,p14067,b14067⟩ .empty .empty)) (.node 34304120820 ⟨3,4,false,p14182,b14182⟩ (.node 34303926339 ⟨3,4,false,p14069,b14069⟩ .empty .empty) (.node 34304315301 ⟨3,4,false,p14183,b14183⟩ .empty .empty))) (.node 34305676668 ⟨3,4,false,p14652,b14652⟩ (.node 34305093225 ⟨3,4,false,p14570,b14570⟩ (.node 34304898744 ⟨3,4,false,p14409,b14409⟩ .empty .empty) (.node 34305287706 ⟨3,4,false,p14571,b14571⟩ .empty .empty)) (.node 34306065630 ⟨3,4,false,p14654,b14654⟩ (.node 34305871149 ⟨3,4,false,p14653,b14653⟩ .empty .empty) (.node 34306260111 ⟨3,4,false,p14655,b14655⟩ .empty .empty))))
theorem b13695 : SubtreeBound4 4 4 false p13695 :=
  checkPartition4_sound d13695 _ _ _ _ (by decide +kernel)
noncomputable def p14736 : PartialMachine 4 := unpackPartial4 36103459032
noncomputable def d14736 : SubtreeDB4 := (.node 37132652484 ⟨3,4,false,p15257,b15257⟩ (.node 36703821879 ⟨3,4,false,p15029,b15029⟩ (.node 36446523516 ⟨3,4,false,p15027,b15027⟩ (.node 36360757395 ⟨3,4,false,p14866,b14866⟩ (.node 36274991274 ⟨3,4,false,p14737,b14737⟩ .empty .empty) .empty) (.node 36532289637 ⟨3,4,false,p15028,b15028⟩ .empty .empty)) (.node 36875354121 ⟨3,4,false,p15207,b15207⟩ (.node 36789588000 ⟨3,4,false,p15030,b15030⟩ .empty .empty) (.node 36961120242 ⟨3,4,false,p15256,b15256⟩ .empty .empty))) (.node 37561483089 ⟨3,4,false,p15549,b15549⟩ (.node 37304184726 ⟨3,4,false,p15547,b15547⟩ (.node 37218418605 ⟨3,4,false,p15386,b15386⟩ .empty .empty) (.node 37389950847 ⟨3,4,false,p15548,b15548⟩ .empty .empty)) (.node 37733015331 ⟨3,4,false,p15551,b15551⟩ (.node 37647249210 ⟨3,4,false,p15550,b15550⟩ .empty .empty) (.node 37818781452 ⟨3,4,false,p15648,b15648⟩ .empty .empty))))
theorem b14736 : SubtreeBound4 4 4 false p14736 :=
  checkPartition4_sound d14736 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part182
